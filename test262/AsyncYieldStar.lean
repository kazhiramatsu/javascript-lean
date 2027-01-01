namespace Case0
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : YieldStarChunks := asyncYieldStarSnapshot% "Case0.body"
def suffix3 := proposal.c3.text ++ ""
def suffix2 := proposal.c2.text ++ suffix3
def suffix1 := proposal.c1.text ++ suffix2
def suffix0 := proposal.c0.text ++ suffix1
def body := suffix0
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (([] : AsyncYieldStar.Tokens)))))

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem restore : body = suffix0 := rfl
theorem block0 : proposal.c0.Verified false := by
  unfold AsyncYieldStar.Piece.Verified
  kernel_rfl
theorem block1 : proposal.c1.Verified proposal.c0.last := by
  unfold AsyncYieldStar.Piece.Verified
  kernel_rfl
theorem block2 : proposal.c2.Verified proposal.c1.last := by
  unfold AsyncYieldStar.Piece.Verified
  kernel_rfl
theorem block3 : proposal.c3.Verified proposal.c2.last := by
  unfold AsyncYieldStar.Piece.Verified
  kernel_rfl
theorem lex : AsyncYieldStar.lexAll body = .ok tokens :=
  AsyncYieldStar.lexical restore (AsyncYieldStar.Piece.join block0 (AsyncYieldStar.Piece.join block1 (AsyncYieldStar.Piece.join block2 (AsyncYieldStar.Piece.join block3 (AsyncYieldStar.final_scan _)))))
theorem parse : AsyncYieldStar.parse tokens = some proposal.program := by kernel_rfl
theorem evaluated : proposal.program.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncYieldStar.Pass strict (script strict raw) :=
  AsyncYieldStar.pass bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncYieldStarComposition.Pass strict (script strict raw) :=
  fun mode => AsyncYieldStarComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
