namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List RegExpSubclass.Slices.Slice × RegExpSubclassCallback.Program × (List RegExpSubclass.ForOf.Cuts.Delta × List RegExpSubclassCallback.Phases.Mark) × (List RegExpSubclass.ForOf.Cuts.Delta × List RegExpSubclassCallback.Phases.Mark) :=
  regExpSubclassCallbackSnapshot% "Case0.body"
def part (n : Nat) := (proposal.1.drop n).headD ⟨"",0,0,[]⟩
def program := proposal.2.1
def plainUpdates := proposal.2.2.1.1
def plainMarks := proposal.2.2.1.2
def strictUpdates := proposal.2.2.2.1
def strictMarks := proposal.2.2.2.2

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
theorem parsed : RegExpSubclassCallback.parse (RegExpSubclass.Slices.tokens pieces) = some program := by kernel_rfl

theorem plain0 : RegExpSubclassCallback.Step false program plainUpdates 0 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain1 : RegExpSubclassCallback.Step false program plainUpdates 1 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain2 : RegExpSubclassCallback.Step false program plainUpdates 2 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain3 : RegExpSubclassCallback.Step false program plainUpdates 3 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain4 : RegExpSubclassCallback.Step false program plainUpdates 4 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain5 : RegExpSubclassCallback.Step false program plainUpdates 5 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain6 : RegExpSubclassCallback.Step false program plainUpdates 6 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain7 : RegExpSubclassCallback.Step false program plainUpdates 7 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain8 : RegExpSubclassCallback.Step false program plainUpdates 8 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain9 : RegExpSubclassCallback.Step false program plainUpdates 9 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain10 : RegExpSubclassCallback.Step false program plainUpdates 10 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain11 : RegExpSubclassCallback.Step false program plainUpdates 11 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain12 : RegExpSubclassCallback.Step false program plainUpdates 12 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain13 : RegExpSubclassCallback.Step false program plainUpdates 13 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain14 : RegExpSubclassCallback.Step false program plainUpdates 14 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plain15 : RegExpSubclassCallback.Step false program plainUpdates 15 :=
  RegExpSubclassCallback.Phases.staged plainMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem plainOk : RegExpSubclassCallback.checkMode false program = true := by
  apply RegExpSubclassCallback.checked (ds := plainUpdates) (by kernel_rfl)
  refine RegExpSubclassCallback.resume plain0 ?_
  refine RegExpSubclassCallback.resume plain1 ?_
  refine RegExpSubclassCallback.resume plain2 ?_
  refine RegExpSubclassCallback.resume plain3 ?_
  refine RegExpSubclassCallback.resume plain4 ?_
  refine RegExpSubclassCallback.resume plain5 ?_
  refine RegExpSubclassCallback.resume plain6 ?_
  refine RegExpSubclassCallback.resume plain7 ?_
  refine RegExpSubclassCallback.resume plain8 ?_
  refine RegExpSubclassCallback.resume plain9 ?_
  refine RegExpSubclassCallback.resume plain10 ?_
  refine RegExpSubclassCallback.resume plain11 ?_
  refine RegExpSubclassCallback.resume plain12 ?_
  refine RegExpSubclassCallback.resume plain13 ?_
  refine RegExpSubclassCallback.resume plain14 ?_
  refine RegExpSubclassCallback.resume plain15 ?_
  unfold RegExpSubclassCallback.Pending
  kernel_rfl

theorem strict0 : RegExpSubclassCallback.Step true program strictUpdates 0 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict1 : RegExpSubclassCallback.Step true program strictUpdates 1 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict2 : RegExpSubclassCallback.Step true program strictUpdates 2 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict3 : RegExpSubclassCallback.Step true program strictUpdates 3 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict4 : RegExpSubclassCallback.Step true program strictUpdates 4 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict5 : RegExpSubclassCallback.Step true program strictUpdates 5 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict6 : RegExpSubclassCallback.Step true program strictUpdates 6 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict7 : RegExpSubclassCallback.Step true program strictUpdates 7 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict8 : RegExpSubclassCallback.Step true program strictUpdates 8 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict9 : RegExpSubclassCallback.Step true program strictUpdates 9 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict10 : RegExpSubclassCallback.Step true program strictUpdates 10 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict11 : RegExpSubclassCallback.Step true program strictUpdates 11 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict12 : RegExpSubclassCallback.Step true program strictUpdates 12 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict13 : RegExpSubclassCallback.Step true program strictUpdates 13 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict14 : RegExpSubclassCallback.Step true program strictUpdates 14 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strict15 : RegExpSubclassCallback.Step true program strictUpdates 15 :=
  RegExpSubclassCallback.Phases.staged strictMarks (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem strictOk : RegExpSubclassCallback.checkMode true program = true := by
  apply RegExpSubclassCallback.checked (ds := strictUpdates) (by kernel_rfl)
  refine RegExpSubclassCallback.resume strict0 ?_
  refine RegExpSubclassCallback.resume strict1 ?_
  refine RegExpSubclassCallback.resume strict2 ?_
  refine RegExpSubclassCallback.resume strict3 ?_
  refine RegExpSubclassCallback.resume strict4 ?_
  refine RegExpSubclassCallback.resume strict5 ?_
  refine RegExpSubclassCallback.resume strict6 ?_
  refine RegExpSubclassCallback.resume strict7 ?_
  refine RegExpSubclassCallback.resume strict8 ?_
  refine RegExpSubclassCallback.resume strict9 ?_
  refine RegExpSubclassCallback.resume strict10 ?_
  refine RegExpSubclassCallback.resume strict11 ?_
  refine RegExpSubclassCallback.resume strict12 ?_
  refine RegExpSubclassCallback.resume strict13 ?_
  refine RegExpSubclassCallback.resume strict14 ?_
  refine RegExpSubclassCallback.resume strict15 ?_
  unfold RegExpSubclassCallback.Pending
  kernel_rfl

theorem evaluated : RegExpSubclassCallback.check program = true :=
  Bool.and_eq_true_iff.mpr ⟨plainOk,strictOk⟩

theorem proved : ∀ strict, RegExpSubclassCallback.Pass strict (script strict raw) :=
  fun strict => RegExpSubclassCallback.pass_parts (strict := strict) bind comment spelling covered parsed evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
