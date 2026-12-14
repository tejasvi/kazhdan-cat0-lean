import P23
/-! `#print axioms` for the library `P23` (expected for every line: propext, Classical.choice,
Quot.sound). The five `*_holds` theorems prove named hypotheses of `PaperIII/Hypotheses/`; the
`*_P23` theorems are paper statements with those hypotheses removed (see FORMALIZATION.md). The
`example`s check that each `*_holds` theorem has exactly the package's hypothesis as its type. -/
#print axioms PaperIII.P23.H_P2_kernel_holds
#print axioms PaperIII.P23.H_MimuraSako_holds
#print axioms PaperIII.P23.H_STV_holds
#print axioms PaperIII.P23.H_PropT_finiteIndex_holds
#print axioms PaperIII.P23.H_Lubotzky_holds
#print axioms PaperIII.P23.corC_gen_P23
#print axioms PaperIII.P23.corC_P23
#print axioms PaperIII.P23.thmAprime_P23
#print axioms PaperIII.P23.thmAprime_inst_P23
#print axioms PaperIII.P23.prop_fpindex_P23
#print axioms PaperIII.P23.thmBprime_P23
#print axioms PaperIII.P23.corCprime_P23
#print axioms PaperIII.P23.thmAprime_T_P23
#print axioms PaperIII.P23.thmAprime_full_P23
#print axioms PaperIII.P23.corQd_P23
#print axioms PaperIII.P23.cor_ur_expansion_P23
#print axioms PaperIII.P23.cor_polyring_expansion_P23
#print axioms PaperIII.P23.thm_allff_SL_P23
#print axioms PaperIII.P23.thm_allff_Sp_P23
#print axioms PaperIII.P23.cor_nilpotent_P23

example : PaperIII.H_P2_kernel := PaperIII.P23.H_P2_kernel_holds
example : PaperIII.H_STV := PaperIII.P23.H_STV_holds
example : PaperIII.H_PropT_finiteIndex := PaperIII.P23.H_PropT_finiteIndex_holds
example : PaperIII.H_Lubotzky := PaperIII.P23.H_Lubotzky_holds
universe w
example : PaperIII.H_MimuraSako.{w} := PaperIII.P23.H_MimuraSako_holds.{w}
