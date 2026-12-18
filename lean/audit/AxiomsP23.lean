import P23
/-! `#print axioms` for the library `P23` (expected for every line: propext, Classical.choice,
Quot.sound). The eight `*_holds` theorems prove named hypotheses of `PaperIII/Hypotheses/`; the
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
#print axioms PaperIII.P23.H_Helly_holds
#print axioms PaperIII.P23.thmA_P23H
#print axioms PaperIII.P23.thmB_P23H
#print axioms PaperIII.P23.corC_P23H
#print axioms PaperIII.P23.thmAprime_P23H
#print axioms PaperIII.P23.thmAprime_full_P23H
#print axioms PaperIII.P23.thmAprime_inst_P23H
#print axioms PaperIII.P23.thmBprime_P23H
#print axioms PaperIII.P23.corCprime_P23H
#print axioms PaperIII.P23.Helly.cubeSperner
#print axioms PaperIII.P23.H_EJZ_holds
#print axioms PaperIII.P23.thmA_P23E
#print axioms PaperIII.P23.thmB_P23E
#print axioms PaperIII.P23.corC_P23E
#print axioms PaperIII.P23.EJZ.heis_bound
#print axioms PaperIII.P23.EJZ.cg_holds
#print axioms PaperIII.P23.EJZ.arr_of_cg
#print axioms PaperIII.P23.H_GS_holds
#print axioms PaperIII.P23.thmA_holds
#print axioms PaperIII.P23.corC_holds
#print axioms PaperIII.P23.thmB_P23G
#print axioms PaperIII.P23.GS.foxSpec_holds
#print axioms PaperIII.P23.GS.gsDim_holds
#print axioms PaperIII.P23.GS.H_GS_of

example : PaperIII.H_P2_kernel := PaperIII.P23.H_P2_kernel_holds
example : PaperIII.H_STV := PaperIII.P23.H_STV_holds
example : PaperIII.H_PropT_finiteIndex := PaperIII.P23.H_PropT_finiteIndex_holds
example : PaperIII.H_Lubotzky := PaperIII.P23.H_Lubotzky_holds
example : PaperIII.H_EJZ := PaperIII.P23.H_EJZ_holds
example : PaperIII.H_GS := PaperIII.P23.H_GS_holds
universe w
example : PaperIII.H_MimuraSako.{w} := PaperIII.P23.H_MimuraSako_holds.{w}
example : PaperIII.H_Helly.{w} := PaperIII.P23.H_Helly_holds.{w}
example : PaperIII.stmt_thmA.{w} := PaperIII.P23.thmA_holds.{w}
example : PaperIII.stmt_corC.{w} := PaperIII.P23.corC_holds.{w}
