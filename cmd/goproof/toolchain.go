package main

import (
	"archive/tar"
	"archive/zip"
	"bytes"
	"compress/gzip"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"time"
)

// The prover stack goproof installs and supports. Every artifact is fetched
// from its official upstream distribution and verified against the sha256
// below before anything is unpacked; nothing third-party is redistributed by
// this project. Changing any pin is a reviewed change (docs/UPDATING.md).

// gobraPin identifies the upstream Gobra build: the official container image
// ghcr.io/viperproject/gobra:v26.09 publishes gobra.jar as one image layer.
// goproof checks the manifest digest, that the manifest lists the layer, the
// layer digest, and finally the jar itself.
var gobraPin = struct {
	Version, Repository, ManifestDigest, LayerDigest, JarPath, JarSHA256, Revision string
	LicenseURL, LicenseSHA256                                                      string
}{
	Version:        "v26.09",
	Repository:     "viperproject/gobra",
	ManifestDigest: "sha256:5e96431b06c2e6209aa767df9153bb4cf8b2620598598f1d7d3f3a74c09c14f9",
	LayerDigest:    "sha256:34b8c5343280183db2e1f7ac985267a61033cd04ed2ee4ee57fcb27d8d0ca071",
	JarPath:        "gobra/gobra.jar",
	JarSHA256:      "3a073bf03a033d4763f5a0a12879b2ad11d2e78475e6aa5758c73c69e44dc943",
	Revision:       "d2c5af5450540c502855e53f4a5af1ba7630c41f",
	LicenseURL:     "https://raw.githubusercontent.com/viperproject/gobra/d2c5af5450540c502855e53f4a5af1ba7630c41f/LICENSE",
	LicenseSHA256:  "6476f170e8f10ea39801cee361549300a453c3e3a1652216f074b9abdd1b14f3",
}

const (
	jreVersion = "21.0.13.1+2" // Eclipse Temurin JRE (Gobra needs Java 21)
	z3Version  = "4.16.0"      // the Z3 release Gobra v26.09 ships in its image
)

type download struct {
	URL    string
	SHA256 string
}

type platformPin struct {
	JRE, Z3  download
	Verified bool   // exercised end to end for this goproof release
	Requires string // OS prerequisite of the upstream binaries
}

var platformPins = map[string]platformPin{
	"darwin/arm64": {
		JRE: download{"https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_aarch64_mac_hotspot_21.0.13.1_2.tar.gz",
			"848feb1906c7de79de4f8391636042193fbd46eff86e26299506c4656f62c260"},
		Z3: download{"https://github.com/Z3Prover/z3/releases/download/z3-4.16.0/z3-4.16.0-arm64-osx-15.7.3.zip",
			"41828fa07d5cb77bfaee326e8e6dac074f26329c09c633f9e66012bb917cf8ae"},
		Verified: true,
		Requires: "macOS 15 or newer on Apple silicon",
	},
	"darwin/amd64": {
		JRE: download{"https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_x64_mac_hotspot_21.0.13.1_2.tar.gz",
			"10cee6ba4cd83fd4613a3f0bb3ef9dddd68c68d5f3ccfcc7e456707c9e1eafe0"},
		Z3: download{"https://github.com/Z3Prover/z3/releases/download/z3-4.16.0/z3-4.16.0-x64-osx-15.7.3.zip",
			"d95519c4f3ed9393bb5f996e514c8f177bb148989bdfc32e95587f0307c4e7b0"},
		Requires: "macOS 15 or newer on Intel",
	},
	"linux/amd64": {
		JRE: download{"https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_x64_linux_hotspot_21.0.13.1_2.tar.gz",
			"18f44fab9065217f3ba61d0eef8a7b5f3c3713aa7293001b0d4ac10ede3850f0"},
		Z3: download{"https://github.com/Z3Prover/z3/releases/download/z3-4.16.0/z3-4.16.0-x64-glibc-2.39.zip",
			"7288c49a5bd6dbafd7b0b0d1f65956b91672da24b08f09242919af159be3418e"},
		Requires: "Linux x86_64 with glibc 2.39 or newer",
	},
	"linux/arm64": {
		JRE: download{"https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_aarch64_linux_hotspot_21.0.13.1_2.tar.gz",
			"52bc58323d9266538a6361a3cf8365fc1186dd9510d7f33f623681c4aabb7e72"},
		Z3: download{"https://github.com/Z3Prover/z3/releases/download/z3-4.16.0/z3-4.16.0-arm64-glibc-2.38.zip",
			"87fcd963d3eecb0f12cf1c3ef0ad74e84a3a7bd3caed5d94445645ef94ae6274"},
		Requires: "Linux arm64 with glibc 2.38 or newer",
	},
}

// pinSetID names one exact combination; it is the toolchain directory name.
func pinSetID() string {
	return fmt.Sprintf("gobra-%s_jre-%s_z3-%s", gobraPin.Version, strings.ReplaceAll(jreVersion, "+", "_"), z3Version)
}

func currentPlatform() string { return runtime.GOOS + "/" + runtime.GOARCH }

const homeMarker = ".goproof-home"

// defaultHome is the per-user cache directory (macOS ~/Library/Caches/goproof,
// Linux $XDG_CACHE_HOME/goproof or ~/.cache/goproof).
func defaultHome() (string, error) {
	base, err := os.UserCacheDir()
	if err != nil {
		return "", fmt.Errorf("no user cache directory (use -home): %v", err)
	}
	return filepath.Join(base, "goproof"), nil
}

func toolchainDir(home string) string { return filepath.Join(home, "toolchains", pinSetID()) }

func managedToolchainFile(home string) string {
	return filepath.Join(toolchainDir(home), "toolchain.json")
}

// installed describes a completed setup.
type installed struct {
	PinSet    string    `json:"pin_set"`
	Platform  string    `json:"platform"`
	Java      string    `json:"java"`
	Gobra     string    `json:"gobra"`
	Z3        string    `json:"z3"`
	JarSHA256 string    `json:"gobra_jar_sha256"`
	Installed time.Time `json:"installed"`
}

var httpClient = &http.Client{Timeout: 20 * time.Minute}

func get(ctx context.Context, url, bearer, accept string) (*http.Response, error) {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, url, nil)
	if err != nil {
		return nil, err
	}
	req.Header.Set("User-Agent", "goproof-setup")
	if bearer != "" {
		req.Header.Set("Authorization", "Bearer "+bearer)
	}
	if accept != "" {
		req.Header.Set("Accept", accept)
	}
	resp, err := httpClient.Do(req)
	if err != nil {
		return nil, err
	}
	if resp.StatusCode != http.StatusOK {
		resp.Body.Close()
		return nil, fmt.Errorf("GET %s: %s", url, resp.Status)
	}
	return resp, nil
}

// fetchVerified downloads url to dst and fails unless its sha256 is want.
func fetchVerified(ctx context.Context, url, bearer, want, dst string, log io.Writer) error {
	fmt.Fprintf(log, "  fetching %s\n", url)
	resp, err := get(ctx, url, bearer, "")
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	tmp := dst + ".part"
	f, err := os.OpenFile(tmp, os.O_CREATE|os.O_TRUNC|os.O_WRONLY, 0o644)
	if err != nil {
		return err
	}
	h := sha256.New()
	_, cerr := io.Copy(io.MultiWriter(f, h), resp.Body)
	if err := f.Close(); cerr == nil {
		cerr = err
	}
	if cerr != nil {
		os.Remove(tmp)
		return fmt.Errorf("download %s: %v", url, cerr)
	}
	got := hex.EncodeToString(h.Sum(nil))
	if got != strings.TrimPrefix(want, "sha256:") {
		os.Remove(tmp)
		return fmt.Errorf("checksum mismatch for %s: got sha256 %s, pinned %s", url, got, want)
	}
	fmt.Fprintf(log, "  verified sha256 %s\n", got)
	return os.Rename(tmp, dst)
}

func fileSHA256(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

// within reports whether p stays inside root (archive path traversal guard).
func within(root, p string) bool {
	rel, err := filepath.Rel(root, p)
	return err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(os.PathSeparator)) && !filepath.IsAbs(rel)
}

func extractTarGz(src, dst string, only map[string]bool) error {
	f, err := os.Open(src)
	if err != nil {
		return err
	}
	defer f.Close()
	gz, err := gzip.NewReader(f)
	if err != nil {
		return err
	}
	tr := tar.NewReader(gz)
	for {
		hdr, err := tr.Next()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		name := filepath.Clean(hdr.Name)
		if only != nil && !only[name] {
			continue
		}
		target := filepath.Join(dst, name)
		if !within(dst, target) {
			return fmt.Errorf("archive entry escapes destination: %s", hdr.Name)
		}
		switch hdr.Typeflag {
		case tar.TypeDir:
			if err := os.MkdirAll(target, 0o755); err != nil {
				return err
			}
		case tar.TypeReg:
			if err := writeEntry(target, tr, os.FileMode(hdr.Mode)&0o755|0o600); err != nil {
				return err
			}
		case tar.TypeSymlink:
			link := hdr.Linkname
			if filepath.IsAbs(link) || !within(dst, filepath.Join(filepath.Dir(target), link)) {
				return fmt.Errorf("archive symlink escapes destination: %s -> %s", hdr.Name, link)
			}
			if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
				return err
			}
			if err := os.Symlink(link, target); err != nil {
				return err
			}
		default:
			// hard links, devices and the like are not expected in these archives
			return fmt.Errorf("unsupported archive entry type %d: %s", hdr.Typeflag, hdr.Name)
		}
	}
}

func writeEntry(target string, r io.Reader, mode os.FileMode) error {
	if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
		return err
	}
	out, err := os.OpenFile(target, os.O_CREATE|os.O_TRUNC|os.O_WRONLY, mode)
	if err != nil {
		return err
	}
	if _, err := io.Copy(out, r); err != nil {
		out.Close()
		return err
	}
	return out.Close()
}

func extractZip(src, dst string) error {
	zr, err := zip.OpenReader(src)
	if err != nil {
		return err
	}
	defer zr.Close()
	for _, zf := range zr.File {
		target := filepath.Join(dst, filepath.Clean(zf.Name))
		if !within(dst, target) {
			return fmt.Errorf("archive entry escapes destination: %s", zf.Name)
		}
		mode := zf.Mode()
		switch {
		case mode.IsDir():
			if err := os.MkdirAll(target, 0o755); err != nil {
				return err
			}
		case mode&os.ModeSymlink != 0:
			return fmt.Errorf("unexpected symlink in archive: %s", zf.Name)
		default:
			rc, err := zf.Open()
			if err != nil {
				return err
			}
			err = writeEntry(target, rc, mode.Perm()&0o755|0o600)
			rc.Close()
			if err != nil {
				return err
			}
		}
	}
	return nil
}

// findFile returns the single path under root whose slash-path ends with suffix.
func findFile(root, suffix string) (string, error) {
	var hits []string
	err := filepath.WalkDir(root, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() && strings.HasSuffix(filepath.ToSlash(p), suffix) {
			hits = append(hits, p)
		}
		return nil
	})
	if err != nil {
		return "", err
	}
	if len(hits) != 1 {
		return "", fmt.Errorf("expected exactly one %s under %s, found %d", suffix, root, len(hits))
	}
	return hits[0], nil
}

func ghcrToken(ctx context.Context, repo string) (string, error) {
	resp, err := get(ctx, "https://ghcr.io/token?scope=repository:"+repo+":pull", "", "")
	if err != nil {
		return "", err
	}
	defer resp.Body.Close()
	var t struct {
		Token string `json:"token"`
	}
	if err := json.NewDecoder(resp.Body).Decode(&t); err != nil || t.Token == "" {
		return "", fmt.Errorf("ghcr anonymous token: %v", err)
	}
	return t.Token, nil
}

// fetchGobra verifies the pinned image manifest, that it lists the pinned
// layer, the layer bytes, and the jar extracted from it.
func fetchGobra(ctx context.Context, dlDir, dstDir string, log io.Writer) (string, error) {
	tok, err := ghcrToken(ctx, gobraPin.Repository)
	if err != nil {
		return "", err
	}
	base := "https://ghcr.io/v2/" + gobraPin.Repository
	resp, err := get(ctx, base+"/manifests/"+gobraPin.ManifestDigest, tok, "application/vnd.oci.image.manifest.v1+json")
	if err != nil {
		return "", err
	}
	manifest, err := io.ReadAll(io.LimitReader(resp.Body, 1<<20))
	resp.Body.Close()
	if err != nil {
		return "", err
	}
	if sum := sha256.Sum256(manifest); "sha256:"+hex.EncodeToString(sum[:]) != gobraPin.ManifestDigest {
		return "", fmt.Errorf("gobra image manifest digest mismatch")
	}
	var m struct {
		Layers []struct{ Digest string } `json:"layers"`
	}
	if err := json.Unmarshal(manifest, &m); err != nil {
		return "", err
	}
	listed := false
	for _, l := range m.Layers {
		listed = listed || l.Digest == gobraPin.LayerDigest
	}
	if !listed {
		return "", fmt.Errorf("pinned gobra layer is not part of image %s", gobraPin.ManifestDigest)
	}
	fmt.Fprintf(log, "  verified image manifest %s (ghcr.io/%s:%s)\n", gobraPin.ManifestDigest, gobraPin.Repository, gobraPin.Version)
	layer := filepath.Join(dlDir, "gobra-layer.tar.gz")
	if err := fetchVerified(ctx, base+"/blobs/"+gobraPin.LayerDigest, tok, gobraPin.LayerDigest, layer, log); err != nil {
		return "", err
	}
	if err := extractTarGz(layer, dstDir, map[string]bool{gobraPin.JarPath: true}); err != nil {
		return "", err
	}
	jar := filepath.Join(dstDir, gobraPin.JarPath)
	sum, err := fileSHA256(jar)
	if err != nil {
		return "", err
	}
	if sum != gobraPin.JarSHA256 {
		return "", fmt.Errorf("gobra.jar sha256 %s, pinned %s", sum, gobraPin.JarSHA256)
	}
	fmt.Fprintf(log, "  verified gobra.jar sha256 %s\n", sum)
	return jar, nil
}

// Setup installs (or re-verifies) the pinned toolchain under home.
func Setup(ctx context.Context, home string, log io.Writer) (*installed, error) {
	plat := currentPlatform()
	pin, ok := platformPins[plat]
	if !ok {
		return nil, fmt.Errorf("platform %s is not supported (supported: darwin/arm64; pinned but unverified: darwin/amd64, linux/amd64, linux/arm64)", plat)
	}
	if !pin.Verified {
		fmt.Fprintf(log, "WARNING: %s is pinned but was not exercised end to end for this release; run `goproof doctor` after setup.\n", plat)
	}
	if existing, err := verifyInstalled(home); err == nil {
		fmt.Fprintf(log, "toolchain %s already installed and verified at %s\n", pinSetID(), toolchainDir(home))
		return existing, nil
	}
	if err := os.MkdirAll(home, 0o755); err != nil {
		return nil, err
	}
	if err := os.WriteFile(filepath.Join(home, homeMarker), []byte("goproof toolchain home; safe to delete with `goproof uninstall`\n"), 0o644); err != nil {
		return nil, err
	}
	final := toolchainDir(home)
	stage := final + ".staging"
	dl := filepath.Join(home, "downloads")
	for _, d := range []string{stage, dl} {
		if err := os.RemoveAll(d); err != nil {
			return nil, err
		}
		if err := os.MkdirAll(d, 0o755); err != nil {
			return nil, err
		}
	}
	defer os.RemoveAll(dl)
	fmt.Fprintf(log, "installing %s for %s (%s) into %s\n", pinSetID(), plat, pin.Requires, final)

	fmt.Fprintln(log, "Gobra "+gobraPin.Version+" (MPL-2.0, Viper project, ETH Zurich):")
	if _, err := fetchGobra(ctx, dl, filepath.Join(stage, "gobra-layer"), log); err != nil {
		return nil, err
	}
	if err := os.MkdirAll(filepath.Join(stage, "LICENSES"), 0o755); err != nil {
		return nil, err
	}
	if err := fetchVerified(ctx, gobraPin.LicenseURL, "", gobraPin.LicenseSHA256, filepath.Join(stage, "LICENSES", "gobra-LICENSE.txt"), log); err != nil {
		return nil, err
	}

	fmt.Fprintln(log, "Eclipse Temurin JRE "+jreVersion+" (GPL-2.0 with Classpath Exception):")
	jreArchive := filepath.Join(dl, "jre.tar.gz")
	if err := fetchVerified(ctx, pin.JRE.URL, "", pin.JRE.SHA256, jreArchive, log); err != nil {
		return nil, err
	}
	if err := extractTarGz(jreArchive, filepath.Join(stage, "jre"), nil); err != nil {
		return nil, err
	}

	fmt.Fprintln(log, "Z3 "+z3Version+" (MIT, Microsoft Research):")
	z3Archive := filepath.Join(dl, "z3.zip")
	if err := fetchVerified(ctx, pin.Z3.URL, "", pin.Z3.SHA256, z3Archive, log); err != nil {
		return nil, err
	}
	if err := extractZip(z3Archive, filepath.Join(stage, "z3")); err != nil {
		return nil, err
	}

	if err := os.RemoveAll(final); err != nil {
		return nil, err
	}
	if err := os.Rename(stage, final); err != nil {
		return nil, err
	}
	inst, err := describe(final)
	if err != nil {
		return nil, err
	}
	data, _ := json.MarshalIndent(inst, "", "  ")
	if err := os.WriteFile(managedToolchainFile(home), append(data, '\n'), 0o644); err != nil {
		return nil, err
	}
	if _, err := verifyInstalled(home); err != nil {
		return nil, fmt.Errorf("installed toolchain does not verify: %v", err)
	}
	fmt.Fprintf(log, "toolchain ready: %s\n", final)
	return inst, nil
}

// describe locates the executables inside an unpacked toolchain directory.
func describe(dir string) (*installed, error) {
	java, err := findFile(filepath.Join(dir, "jre"), "/bin/java")
	if err != nil {
		return nil, err
	}
	z3, err := findFile(filepath.Join(dir, "z3"), "/bin/z3")
	if err != nil {
		return nil, err
	}
	return &installed{PinSet: pinSetID(), Platform: currentPlatform(), Java: java,
		Gobra: filepath.Join(dir, "gobra-layer", gobraPin.JarPath), Z3: z3,
		JarSHA256: gobraPin.JarSHA256, Installed: time.Now().UTC()}, nil
}

// verifyInstalled re-checks a managed toolchain: the jar against its pin and
// both executables by running them and matching their versions.
func verifyInstalled(home string) (*installed, error) {
	data, err := os.ReadFile(managedToolchainFile(home))
	if err != nil {
		return nil, fmt.Errorf("toolchain %s is not installed under %s (run `goproof setup`)", pinSetID(), home)
	}
	var inst installed
	if err := json.Unmarshal(data, &inst); err != nil {
		return nil, fmt.Errorf("%s: %v", managedToolchainFile(home), err)
	}
	if inst.PinSet != pinSetID() || inst.Platform != currentPlatform() {
		return nil, fmt.Errorf("installed toolchain %s/%s does not match %s/%s", inst.PinSet, inst.Platform, pinSetID(), currentPlatform())
	}
	sum, err := fileSHA256(inst.Gobra)
	if err != nil {
		return nil, err
	}
	if sum != gobraPin.JarSHA256 {
		return nil, fmt.Errorf("gobra.jar changed since setup (sha256 %s)", sum)
	}
	jv, err := exec.Command(inst.Java, "-version").CombinedOutput()
	if err != nil || !bytes.Contains(jv, []byte(strings.SplitN(jreVersion, "+", 2)[0])) {
		return nil, fmt.Errorf("java %s does not report %s: %v %s", inst.Java, jreVersion, err, firstLine(jv))
	}
	zv, err := exec.Command(inst.Z3, "--version").CombinedOutput()
	if err != nil || !bytes.Contains(zv, []byte("Z3 version "+z3Version)) {
		return nil, fmt.Errorf("z3 %s does not report %s: %v %s", inst.Z3, z3Version, err, firstLine(zv))
	}
	return &inst, nil
}

func firstLine(b []byte) string {
	s := strings.TrimSpace(string(b))
	if i := strings.IndexByte(s, '\n'); i >= 0 {
		s = s[:i]
	}
	return s
}

// Uninstall removes home, but only if setup created it.
func Uninstall(home string, log io.Writer) error {
	if _, err := os.Stat(filepath.Join(home, homeMarker)); err != nil {
		if errors.Is(err, os.ErrNotExist) {
			if _, serr := os.Stat(home); errors.Is(serr, os.ErrNotExist) {
				fmt.Fprintf(log, "nothing to remove: %s does not exist\n", home)
				return nil
			}
		}
		return fmt.Errorf("refusing to delete %s: it has no %s marker, so goproof did not create it", home, homeMarker)
	}
	if err := os.RemoveAll(home); err != nil {
		return err
	}
	fmt.Fprintf(log, "removed %s\n", home)
	return nil
}
