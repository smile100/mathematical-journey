# Mathematical Journey

[中文主页](../README.md) · [Reproduction](Reproduction.md) · [Formalization record](../formalization.yaml) · [Citation](../CITATION.cff)

## 01 · One reversal suffices for robust terminal discrimination of two oscillator models

An actuator can push or pull, but its gain drifts during the experiment. Given one final displacement measurement, which command keeps two candidate frequencies as distinguishable as possible even under the least favorable gains?

[Manuscript](../01-robust-oscillators/theory/DriveLab-07.pdf) · [Supplement](../01-robust-oscillators/theory/DriveLab-07-Supplement.pdf) · [Lean sources](../01-robust-oscillators/theory/lean) · [Numerical protocols](../01-robust-oscillators/theory/README.md) · [Spring study, in Chinese](../01-robust-oscillators/spring/SpringLab-01.pdf)

For two undamped models with $0<w<z\le1$, $0<T\le4/5$, independent gain functions in $[1-\rho,1+\rho]$ with $0\le\rho<1$, and a common Lipschitz bound $L\ge0$, a peak-bounded optimizer can be chosen to push, pull and stop. Any phase may be empty. The command also minimizes integrated squared amplitude **among exact maximizers**. The target is the difference in forced displacement, with free responses removed or equal.

Start with [the model](../01-robust-oscillators/theory/lean/RateBase.lean), [the switch structure](../01-robust-oscillators/theory/lean/Optimal.lean) and [the joint conclusion](../01-robust-oscillators/theory/lean/Energy.lean). The formal development starts at the convolution model. Its scope excludes the physical derivation, floating-point experiments and originality assessment.

**What changes with a second measurement?** On the specified spring grid, 44,466 settings passed with this command while all five single-readout comparators failed. Allowing constant force and a choice of five two-readout schedules reduced this count to 2,013. None of these had a margin of at least 20% over the threshold. The second measurement changes the observation budget. These grid counts have no field-probability interpretation.

[The full snapshot](../study-01.tar.xz) includes six large CSV tables. Run `python3 tools/check.py` after cloning to restore the six tables and check the results. Run the independent Lean build as described in the reproduction guide.

This is an anonymous, AI-assisted research draft. ChatGPT and Codex contributed to the mathematics, code, proof scripts, literature searches and exposition. External peer review, hardware testing and independent formal statement review remain open. The version identifies an artifact snapshot, without claiming priority or assigning individual authorship. No open license has been selected.
