namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List RegExpSubclass.Slices.Slice × RegExpSubclassReplace.Program ×
    List RegExpSubclass.ForOf.Cuts.Delta × List RegExpSubclassReplace.Phases.Mark :=
  regExpSubclassReplaceSnapshot% "Case0.body"
def part (n : Nat) := (proposal.1.drop n).headD ⟨"",0,0,[]⟩
def program := proposal.2.1
def updates := proposal.2.2.1
def marks := proposal.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl

theorem valid0 : (part 0).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid1 : (part 1).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid2 : (part 2).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid3 : (part 3).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid4 : (part 4).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid5 : (part 5).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid6 : (part 6).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid7 : (part 7).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid8 : (part 8).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid9 : (part 9).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid10 : (part 10).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid11 : (part 11).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid12 : (part 12).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid13 : (part 13).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid14 : (part 14).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid15 : (part 15).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def pieces := [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10,part 11,part 12,part 13,part 14,part 15]
theorem covered : RegExpSubclass.Slices.Covered 0 pieces := by
  refine .next (by kernel_rfl) valid0 ?_
  refine .next (by kernel_rfl) valid1 ?_
  refine .next (by kernel_rfl) valid2 ?_
  refine .next (by kernel_rfl) valid3 ?_
  refine .next (by kernel_rfl) valid4 ?_
  refine .next (by kernel_rfl) valid5 ?_
  refine .next (by kernel_rfl) valid6 ?_
  refine .next (by kernel_rfl) valid7 ?_
  refine .next (by kernel_rfl) valid8 ?_
  refine .next (by kernel_rfl) valid9 ?_
  refine .next (by kernel_rfl) valid10 ?_
  refine .next (by kernel_rfl) valid11 ?_
  refine .next (by kernel_rfl) valid12 ?_
  refine .next (by kernel_rfl) valid13 ?_
  refine .next (by kernel_rfl) valid14 ?_
  refine .next (by kernel_rfl) valid15 ?_
  exact .nil

theorem spelling : body = RegExpSubclass.Slices.join (pieces.map RegExpSubclass.Slices.Slice.text) := by kernel_rfl
theorem parsed : RegExpSubclassReplace.parse (RegExpSubclass.Slices.tokens pieces) = some program := by kernel_rfl

theorem step0 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 0 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step1 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 1 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step2 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 2 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step3 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 3 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step4 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 4 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step5 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 5 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step6 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 6 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step7 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 7 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step8 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 8 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step9 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 9 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step10 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 10 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step11 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 11 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step12 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 12 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step13 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 13 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step14 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 14 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step15 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 15 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step16 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 16 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step17 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 17 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step18 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 18 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step19 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 19 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step20 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 20 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step21 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 21 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step22 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 22 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step23 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 23 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step24 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 24 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem step25 : RegExpSubclass.ForOf.Cuts.Step
    RegExpSubclassReplace.call (RegExpSubclassReplace.plan program) updates 25 :=
  RegExpSubclassReplace.Phases.staged marks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem evaluated : RegExpSubclassReplace.check program = true := by
  apply RegExpSubclassReplace.checked (ds := updates) (by kernel_rfl)
  refine RegExpSubclass.ForOf.Cuts.resume step0 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step1 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step2 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step3 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step4 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step5 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step6 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step7 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step8 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step9 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step10 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step11 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step12 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step13 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step14 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step15 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step16 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step17 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step18 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step19 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step20 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step21 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step22 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step23 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step24 ?_
  refine RegExpSubclass.ForOf.Cuts.resume step25 ?_
  unfold RegExpSubclass.ForOf.Cuts.Pending
  kernel_rfl

theorem proved : ∀ strict, RegExpSubclassReplace.Pass strict (script strict raw) :=
  fun strict => RegExpSubclassReplace.pass_parts (strict := strict) bind comment spelling covered parsed evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
