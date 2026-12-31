import AlgebraicCutoff
import RankCertificate

/-- info: 'Square4.Cutoff.all_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Square4.Cutoff.all_sizes

/-- info: 'Square4.Cutoff.exact_qubit_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Square4.Cutoff.exact_qubit_cutoff

/-- info: 'Square4.Cutoff.exact_algebraic_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Square4.Cutoff.exact_algebraic_cutoff

/-- info: 'Square4.Cutoff.exact_open_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Square4.Cutoff.exact_open_cutoff

#check Square4.Cutoff.exact_open_cutoff
#check Square4.Cutoff.all_sizes
#check Square4.Cutoff.exact_qubit_cutoff
#check Square4.Cutoff.exact_algebraic_cutoff


/-- info: 'Square4.Certificate.mod2_full_rank' depends on axioms: [Quot.sound, propext, Classical.choice] -/
#guard_msgs in
#print axioms Square4.Certificate.mod2_full_rank

/-- info: 'Square4.Certificate.complex_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Square4.Certificate.complex_null
