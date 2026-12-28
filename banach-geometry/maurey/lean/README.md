# Conditional distortion checks

This package isolates the deductions from the trial and frame hypotheses. It makes no claim to a proof of the analytic construction or the complete lattice theorem in Lean. See the accompanying review for the exact correspondence.

The individual source modules were checked with Lean 4.36.0 on a prepared local cache. This Lake wrapper is for a future clean environment. Its independent build has not yet been tested. The first dependency resolution requires network access. No external build or submission has been requested.

    lake update
    lake exe cache get
    lake build
    lake env leanchecker -v MaureyTrials
    lake env leanchecker -v MaureyFrames

The generated manifest should be retained for a public replay. The API for the moment step accepts a positive mean on the two statistics. The finite specialization is in MaureyMoments.lean.
