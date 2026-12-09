# Amendments to the register

None. The register was not changed after the freeze, and no registered claim failed.

## Notes recorded after the runs (not amendments)

* N7: the smallest margin, -0.0071, occurs at F = 1 on rings of 4, 6, 8 and 12 sites, where
  F equals the exact threshold Fc+(N) = 1. At the threshold the approach to the uniform state
  is slow, so the finite-time mean over T = 400 is still slightly below 1. The registered
  allowance is 5/T = 0.0125, and the finite-time inequalities with the exact constants (the
  rigorous statement) hold in every run.
* K2: the wrong model does not conserve energy and its solutions blow up before t = 2, which
  is why the twin's residual is of order 1e28.
* Figures and `emulator_checks.py` were produced after the freeze. They are descriptive and
  are not registered claims.

## Paper version 2 (2026-12-09, after the runs)

* Prose of the paper revised for readability (longer connected sentences in the introduction,
  formalization, validation, emulator and limits sections). No number, equation, citation,
  theorem, Lean file or validation script changed; `verify_freeze.py` still passes.
* Correction of fact. The register and version 1 of the paper say the exploratory script
  "suggested the bound". The bound was derived on paper first; the script was run to test it.
  What the script showed that had not been predicted was the value -0.5000 on the rings of 4, 8
  and 12 sites at F = -0.8 and -1.5, which led to the two-valued equilibria. The register is
  frozen and keeps its wording; this note is the correction.

## Paper version 3 (2026-12-09, after the runs)

* Lean: `Lorenz96/Existence.lean` (global existence, uniqueness, the semiflow) and
  `Lorenz96/Main.lean` (boundedness of the mean, existence of limit points, the main theorems
  for the trajectory through an arbitrary initial state) were added, with their axiom audit in
  `AuditExistence.lean`. The five Lean files and `Audit.lean` hashed at the freeze are
  unchanged; `verify_freeze.py` still passes.
* Paper: every reference checked against the publisher or arXiv record. Added Karimi and Paul
  (2010), Gallavotti and Lucarini (2014) and van Kekem and Sterk (2018, Nonlinear Processes in
  Geophysics); DOIs added. The sentence on coexisting stable waves now cites the paper that
  explains them.
* Paper: Proposition on well-posedness added to Section 2; the exact-ring constants now have
  their proof in the text (circulant matrix); the untested statement on the two-scale model was
  removed.
* Paper: the statement on the use of AI was rewritten to say what the model did (literature
  search, derivation and proofs, Lean code, validation scripts, drafting), with a section on
  how the results were obtained and checked. Versions 1 and 2 described that role as review
  and Lean coding, which understated it.
* No registered number, tolerance or validation script changed.

## Paper version 4 (2026-12-09)

* The statement on the use of AI (Section 9 and the declaration before "Code and data") and the
  matching README paragraph were taken out at the author's request while he rewrites the text.
  The statement is to be written again, to match the final text, before the paper is posted or
  submitted. Nothing else changed.

## Paper version 5 (2026-12-09)

* Revised the title and prose, corrected the ring-specific threshold statements and clarified
  how the finite-time inequalities relate to the long-time interval. The paper now derives
  convergence at finite exact thresholds from the energy and mean bounds.
* Restored the AI assistance statement and recorded the role of the version 5 review.
* Updated the post-freeze emulator helper to support small rings. The Lean sources, frozen
  protocol, and registered validation files and results are unchanged.

## Paper version 6 (2026-12-09)

* Identified exactly which multiples of five have positive threshold \(2/\sqrt{5}\) and
  checked the classification numerically through 2,000 sites.
* Derived an explicit finite-time bound on the lower deficit in the emulator section.
  The ring-specific inequality gives a \(1/T\) bound away from the threshold and a
  \(1/\sqrt{T}\) bound at it.
