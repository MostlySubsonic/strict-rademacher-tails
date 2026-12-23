# Changes · 23 December 2026

## Version 2.3 · 23 December 2026

This version corrects credits and dates. It changes no theorem, proof or computation.

* Dated two of Barritz's results to September 2026 instead of October, and cited his two-gain argument.
* Credited Keller and Klein's Lemmas 2.1 and 5.2 in §4. The case r=2 of Lemma 5 is their inequality after rescaling.
* Stated what Edelman claimed in each version and why the general rule fails.
* Added a paragraph to §1 on the inclusive tails at √3 and 2. The values follow from Theorem 1. They also follow from results of Fang and Huang, Koegler, and Henry, which the paper had cited only for methods. Nothing in the proof uses the paragraph.
* Linked Koegler and Henry by DOI and fixed the arXiv versions cited for Fang and Huang and for Javanmard, Mirrokni and Woodruff.
* Fixed the typesetting of the audit command in §7. It printed one dash where the command needs two hyphens.
* The corrections come from a literature check by Anthropic Claude (Opus 5.6), which also drafted and applied them. It did not review the proof.
* Every program, numerical witness, Lean file, expected report and recorded log is byte-identical to version 2.2. The unchanged document check in repair_checks.py opens the paper by its v2.2 name, so that TeX file stays in paper/ beside the new one.
* The full offline replay, including the Lean build, was run for version 2.2 and was not repeated. The public numerical check was rerun on this version.

## Version 2.2 · 20 December 2026

* Preserved version 2.1 and its preprint. Expanded the attribution of the witnesses, stopping, central estimate, conditional estimates, compensation, matching, projections and recent Fourier work. See literature.md.
* Recorded Lowther’s interval from 2 up to, but excluding, 3/√2 as an unnumbered corollary. The numbered statements and original proofs remain unchanged. The exact eight-sign check in review/plateau.py is independent of the replay.
* The publication copy adds Connor Nichols’s ORCID, the versioned GitHub link and a description of the public files. The proof, numerical inputs, programs, Lean reports and AI disclosures are unchanged from the archived v2.2 draft.
* The documentation regression now reads the new TeX filename and the replay announces its new version. The mathematical checker, coefficients, witnesses, split and pricing rules, expected reports, Lean files and offline runtime are unchanged. The historical repair files retain their original version labels.

## Version 2.1

* Froze the supplied v2 offline ZIPs, checked both manifests, and ran the unmodified replay in a separate copy.
* Corrected the last two singleton charges at zero variance. Added exact positive, negative and tie controls for the applicable branches.
* Added the missing separation and partition hypotheses, corrected the registry links, distinguished the two functions and acknowledged the independent AI audit.
* Added five local Lean results and rejection of the weakened group-count premise. The endpoint statement and the three remaining region hypotheses are unchanged.
* Compared all three main traces at both precisions and both singleton trees in full. The recorded decisions and costs agree. The diagnostic scripts are in review/. The historical recheck logs and repair notes are retained in the separate offline archive.

## Version 2

* Froze v1 archive, paper source and PDF by SHA-256. Kept the priority and literature record closed.
* Replaced three sequential reductions by a simultaneous induction and a single .073 gap proof. Removed the strip mesh, separate capped chamber and all five ratio covers.
* Reduced the perturbation claim to the nonnegative singleton region. Added the intersecting-pair bound, three-sign comparison and projected distance estimate for frequency bands.
* Rebuilt the coefficient calculation as a deterministic traversal using 135 integer polynomials. A coarser variance schedule and deletion of matching left open boxes in exploratory tests. The released schedule closes all roots.
* During audit, one implementation skipped an angular improvement on small signed terms when the other could still use it. Removed that shortcut in the independent check, then compared every used signed bound. Both precision runs agree. The primary traversal was also checked with GCC undefined-behavior instrumentation.
* Added and pinned the two new Lean results. Kept the remaining region hypotheses visible. Wrote a separate article and divided the archived runtime between two ordinary ZIPs.
