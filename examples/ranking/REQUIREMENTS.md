# Top-k ranking — requirements (written before the implementation)

R1. Given n candidate scores and 0 <= k <= n, ranking returns an ordering of
    all n candidate indices: every index in [0, n) appears exactly once.
R2. The first k entries of the ordering are the k highest-scoring candidates,
    in non-increasing score order. No candidate outside the first k scores
    higher than any candidate inside it.
R3. Ties may be broken in any order; ranking must not read or write anything
    except the scores (read-only) and its own result.
R4. Ranking always terminates and never indexes out of range or overflows.
