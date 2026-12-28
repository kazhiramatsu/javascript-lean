namespace Case0

def header := include_str "Case0.header"
def body := include_str "Case0.body"
def raw := header ++ body
def proposal : String × String × Option RegExpTextScan.Tokens × Option RegExpTextScan.Tokens ×
    RegExpTextScan.Tokens × RegExpTextCollect.Program × (Nat × Nat) ×
    List RegExpTextCollect.Cuts.Delta := regExpTextCollectSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.1
def updates := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpTextScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpTextScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpTextScan.first proposal.1 = proposal.2.2.1 :=
  RegExpTextScan.first_width width start
theorem right : RegExpTextScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpTextScan.second_offset width suffix continuation
theorem joined : RegExpTextScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpTextScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpTextScan.lex_stages splitText left right joined
theorem parse : RegExpTextCollect.parse tokens = some program := by kernel_rfl
theorem step0a : RegExpTextCollect.Cuts.Part program updates 0 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step0b : RegExpTextCollect.Cuts.Part program updates 0 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step0c : RegExpTextCollect.Cuts.Part program updates 0 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step0d : RegExpTextCollect.Cuts.Part program updates 0 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step0e : RegExpTextCollect.Cuts.Last program updates 0 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step1a : RegExpTextCollect.Cuts.Part program updates 1 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step1b : RegExpTextCollect.Cuts.Part program updates 1 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step1c : RegExpTextCollect.Cuts.Part program updates 1 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step1d : RegExpTextCollect.Cuts.Part program updates 1 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step1e : RegExpTextCollect.Cuts.Last program updates 1 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step2a : RegExpTextCollect.Cuts.Part program updates 2 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step2b : RegExpTextCollect.Cuts.Part program updates 2 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step2c : RegExpTextCollect.Cuts.Part program updates 2 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step2d : RegExpTextCollect.Cuts.Part program updates 2 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step2e : RegExpTextCollect.Cuts.Last program updates 2 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step3a : RegExpTextCollect.Cuts.Part program updates 3 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step3b : RegExpTextCollect.Cuts.Part program updates 3 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step3c : RegExpTextCollect.Cuts.Part program updates 3 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step3d : RegExpTextCollect.Cuts.Part program updates 3 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step3e : RegExpTextCollect.Cuts.Last program updates 3 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step4a : RegExpTextCollect.Cuts.Part program updates 4 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step4b : RegExpTextCollect.Cuts.Part program updates 4 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step4c : RegExpTextCollect.Cuts.Part program updates 4 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step4d : RegExpTextCollect.Cuts.Part program updates 4 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step4e : RegExpTextCollect.Cuts.Last program updates 4 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step5a : RegExpTextCollect.Cuts.Part program updates 5 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step5b : RegExpTextCollect.Cuts.Part program updates 5 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step5c : RegExpTextCollect.Cuts.Part program updates 5 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step5d : RegExpTextCollect.Cuts.Part program updates 5 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step5e : RegExpTextCollect.Cuts.Last program updates 5 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step6a : RegExpTextCollect.Cuts.Part program updates 6 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step6b : RegExpTextCollect.Cuts.Part program updates 6 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step6c : RegExpTextCollect.Cuts.Part program updates 6 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step6d : RegExpTextCollect.Cuts.Part program updates 6 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step6e : RegExpTextCollect.Cuts.Last program updates 6 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step7a : RegExpTextCollect.Cuts.Part program updates 7 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step7b : RegExpTextCollect.Cuts.Part program updates 7 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step7c : RegExpTextCollect.Cuts.Part program updates 7 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step7d : RegExpTextCollect.Cuts.Part program updates 7 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step7e : RegExpTextCollect.Cuts.Last program updates 7 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step8a : RegExpTextCollect.Cuts.Part program updates 8 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step8b : RegExpTextCollect.Cuts.Part program updates 8 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step8c : RegExpTextCollect.Cuts.Part program updates 8 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step8d : RegExpTextCollect.Cuts.Part program updates 8 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step8e : RegExpTextCollect.Cuts.Last program updates 8 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step9a : RegExpTextCollect.Cuts.Part program updates 9 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step9b : RegExpTextCollect.Cuts.Part program updates 9 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step9c : RegExpTextCollect.Cuts.Part program updates 9 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step9d : RegExpTextCollect.Cuts.Part program updates 9 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step9e : RegExpTextCollect.Cuts.Last program updates 9 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step10a : RegExpTextCollect.Cuts.Part program updates 10 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step10b : RegExpTextCollect.Cuts.Part program updates 10 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step10c : RegExpTextCollect.Cuts.Part program updates 10 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step10d : RegExpTextCollect.Cuts.Part program updates 10 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step10e : RegExpTextCollect.Cuts.Last program updates 10 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl
theorem step11a : RegExpTextCollect.Cuts.Part program updates 11 .collect := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step11b : RegExpTextCollect.Cuts.Part program updates 11 .first := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step11c : RegExpTextCollect.Cuts.Part program updates 11 .second := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step11d : RegExpTextCollect.Cuts.Part program updates 11 .join := by
  unfold RegExpTextCollect.Cuts.Part
  kernel_rfl
theorem step11e : RegExpTextCollect.Cuts.Last program updates 11 := by
  unfold RegExpTextCollect.Cuts.Last
  kernel_rfl

theorem evaluated : RegExpTextCollect.check program = true := by
  apply RegExpTextCollect.Cuts.checked (ds := updates)
  refine RegExpTextCollect.Cuts.resume step0a step0b step0c step0d step0e ?_
  refine RegExpTextCollect.Cuts.resume step1a step1b step1c step1d step1e ?_
  refine RegExpTextCollect.Cuts.resume step2a step2b step2c step2d step2e ?_
  refine RegExpTextCollect.Cuts.resume step3a step3b step3c step3d step3e ?_
  refine RegExpTextCollect.Cuts.resume step4a step4b step4c step4d step4e ?_
  refine RegExpTextCollect.Cuts.resume step5a step5b step5c step5d step5e ?_
  refine RegExpTextCollect.Cuts.resume step6a step6b step6c step6d step6e ?_
  refine RegExpTextCollect.Cuts.resume step7a step7b step7c step7d step7e ?_
  refine RegExpTextCollect.Cuts.resume step8a step8b step8c step8d step8e ?_
  refine RegExpTextCollect.Cuts.resume step9a step9b step9c step9d step9e ?_
  refine RegExpTextCollect.Cuts.resume step10a step10b step10c step10d step10e ?_
  refine RegExpTextCollect.Cuts.resume step11a step11b step11c step11d step11e ?_
  unfold RegExpTextCollect.Cuts.Pending
  kernel_rfl
theorem proved : ∀ strict, RegExpTextCollect.Pass strict (script strict raw) :=
  fun strict => RegExpTextCollect.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
