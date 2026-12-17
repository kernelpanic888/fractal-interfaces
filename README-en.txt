FI-01 · Draft · Fractal Interfaces
What if reality itself is the boundary between the first nothing and the second nothing?
And everything is already inside.

Everything Within the Point · 17 December 2026
Aleksey Salkutsan proposed the hypothesis and posed the central question.
Lina, AI assistant, worked on the Lean formalization, verification and editing.

Reading the map
Extract the archive. Open interface-en.html for English or interface.html for Russian in your browser. The RU and EN buttons at the top of either file switch languages without reloading. The text, diagrams and proofs work offline. The six linked works from Chambers of Reason are listed under #chertogi. External links require internet access. Some readers open in Russian and have their own EN button.

Checking the proofs
Install Elan and Git. With internet access, run these commands in the directory containing lakefile.toml.

lake update
lake exe cache get
lake env lean -DwarningAsError=true Point.lean

The project uses Lean 4.31.0 and the Mathlib revision pinned in lakefile.toml. Dependencies and caches are not bundled. Lean-check-en.txt records the run with a local Mathlib build. Lean exited with code 0. All 152 dependency reports from #print axioms are free of sorryAx.
Sections I–XXI of Point.lean match the 21 groups in the verification record. The 148 theorems include auxiliary lemmas. Four equivalences are checked separately.
The graphs use finite addresses. InfiniteAdj defines one possible adjacency relation for infinite addresses. Whether it describes anything physical remains open.

Foam and observation
See #foam for the diagram, #selfFoam for the Boundary of Self and its internal controller, and #memoryRun for the sensor history and the controller’s decisions. Sections XIII–XVIII contain 28 theorems. The sensor experiment is classical. The animation illustrates a model. Neither physical quantum foam nor consciousness has been formalized.

How a boundary preserves a distinction
See #keeping for the question, #keepBoard for the diagram and #keepLimit for the threshold. Sections XIX–XXI contain 22 theorems. The model assumes two markers on a line and a feedback rule. Start at the midpoint and use proportional feedback with 0 < k < 1. Strict separation is guaranteed at every finite step for every allowed displacement exactly when D ≤ kh. A uniform positive margin is guaranteed exactly when D < kh. These results do not establish personal identity.

Files
The previews folder contains diagrams in both languages. The suffix -en marks the English files. The recursion animation in recursion.gif is shared. FI-01-distinction-en.gif and FI-01-distinction.gif show the same experiment in English and Russian. Board-check-en.txt and Board-check.txt record the browser tests. README.txt is the Russian guide.
