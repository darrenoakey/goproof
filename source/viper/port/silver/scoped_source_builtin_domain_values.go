// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BuiltinDomainAwareSymbolConverter actual retained
// DomainType.typVarsMap source value owner, no raw projection.
package silver
import "gobra-direct/viper/deps/scalachamp"
func ScopedSourceBuiltinDomainTypeValues(d *DomainType)(scalachamp.Map[*TypeVar,Type],bool){return sourceDomainTypeFullMapView(d)}
