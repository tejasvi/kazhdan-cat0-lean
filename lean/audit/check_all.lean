import PaperIII
/-! Environment-level proof check.
For EVERY theorem in the environment whose conclusion (after stripping all binders) is a constant
`PaperIII.stmt_*`, print: name, target statement, the heads of all binder types (hypotheses), and the
axioms it depends on. Also list every `stmt_*` definition with no unconditional proof. -/
open Lean Meta Elab Command

def headName? (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const n _ => some n
  | _ => none

def isStmtName (n : Name) : Bool :=
  n.getPrefix == `PaperIII && (n.getString!.startsWith "stmt_")

elab "#check_stmt_theorems" : command => do
  let env ← getEnv
  let thms : Array (Name × Expr) := env.constants.fold (init := #[]) fun acc n ci =>
    match ci with
    | .thmInfo ti => acc.push (n, ti.type)
    | _ => acc
  let mut lines : Array String := #[]
  let mut uncond : Std.HashSet Name := {}
  for (n, ty) in thms do
    let res ← liftTermElabM <| forallTelescope ty fun xs body => do
      match headName? body with
      | some h =>
        if isStmtName h then
          let mut hyps : Array String := #[]
          for x in xs do
            let t ← inferType x
            hyps := hyps.push (match headName? t with | some hn => toString hn | none => "?")
          return some (h, hyps)
        else return none
      | none => return none
    if let some (h, hyps) := res then
      let axs ← collectAxioms n
      if hyps.isEmpty then uncond := uncond.insert h
      lines := lines.push s!"THM {n} : {h} | hyps={hyps.toList} | axioms={axs.toList}"
  for l in lines.qsort (· < ·) do logInfo l
  let stmts : Array Name := env.constants.fold (init := #[]) fun acc n ci =>
    match ci with
    | .defnInfo _ => if isStmtName n then acc.push n else acc
    | _ => acc
  let missing := (stmts.filter fun s => !uncond.contains s).qsort (fun a b => a.toString < b.toString)
  logInfo s!"SUMMARY stmt defs={stmts.size} unconditionally proved={uncond.size} theorems listed={lines.size}"
  for s in missing do logInfo s!"NO-UNCOND-PROOF {s}"
  -- headline theorems that do not conclude a `stmt_`:
  -- conclusions headed by a named hypothesis `PaperIII.H_*`, everything declared in
  -- `PaperIII.Proofs.Unconditional`, and an explicit list.
  let explicit : List Name := [`PaperIII.Flg.flagDist_triangle, `PaperIII.Flg.flagDist_metric,
    -- internal lemmas named in the paper's summary
    `ThmA.lemma_nilpotent, `PaperIII.Sec3.prop_uniform,
    `PaperIII.AuxFFProof.degree_lemma_i, `PaperIII.AuxFFProof.degree_lemma_ii,
    `PaperIII.AuxFFProof.coarse_lift, `PaperIII.AuxFFProof.finite_lifts]
  let mut extra : Array String := #[]
  for (n, ty) in thms do
    let modOk : Bool := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]! == `PaperIII.Proofs.Unconditional
      | none => false
    let hHead ← liftTermElabM <| forallTelescope ty fun _ body => do
      match headName? body with
      | some h => return (h.getPrefix == `PaperIII && h.getString!.startsWith "H_")
      | none => return false
    if modOk || hHead || explicit.contains n then
      let axs ← collectAxioms n
      extra := extra.push s!"EXTRA {n} | axioms={axs.toList}"
  for l in extra.qsort (· < ·) do logInfo l

#check_stmt_theorems
