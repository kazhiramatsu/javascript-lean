import Test262HTMLDDANullishRead

/-! Kernel obligations are independent per segment. The final theorem
recovers the original Script in either mode, the complete role list and
a semantic derivation for every proposed group. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDANullish

structure Valid (r : Role) (p : Piece) : Prop where
  boundary : starts r p.text = true
  lex : lexAll p.text = some p.tokens
  parsed : parse r p.tokens = some p.plan
  ok : check p.plan = true

structure Segment (r : Role) (p : Piece) : Prop where
  boundary : starts r p.text = true
  scanned : Scanned true (bytes p.text) [] p.tokens
  safe : HTMLDDANullish.safe p.tokens = true
  parsed : parse r p.tokens = some p.plan
  verified : Verified p.plan

theorem valid {r p} (ok : Valid r p) : Segment r p := by
  have parsed := ok.parsed
  unfold parse at parsed
  obtain ⟨_,yes,_⟩ := Objects.Assign.bind_some_iff.mp parsed
  exact ⟨ok.boundary,scanned (fuel := (bytes p.text).length) ok.lex,
    GeneratorMeta.guarded yes,ok.parsed,verified ok.ok⟩

inductive Covered : List Role → List Piece → Prop where
  | endOfInput : Covered [] []
  | next : Segment r p → Covered rs ps → Covered (r::rs) (p::ps)

theorem every {rs ps} (h : Covered rs ps) {p} (mem : p ∈ ps) : Verified p.plan := by
  induction h with
  | endOfInput => cases mem
  | next segment _ ih =>
    cases mem with
    | head => exact segment.verified
    | tail _ hit => exact ih hit

theorem same_count {rs ps} (h : Covered rs ps) : ps.length = rs.length := by
  induction h with
  | endOfInput => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

def sources : List Piece → List EvalCall
  | [] => []
  | p::ps => p.plan.calls ++ sources ps

theorem checked_sources {rs ps} (h : Covered rs ps) :
    ∀ c ∈ sources ps, EvalResult c := by
  induction h with
  | endOfInput => intro c mem; cases mem
  | next segment _ ih =>
    intro c mem
    rw [sources] at mem
    rcases List.mem_append.mp mem with earlier | later
    · exact calls segment.verified _ earlier
    · exact ih c later

def spelling : List Piece → String
  | [] => ""
  | p::ps => p.text ++ spelling ps

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header ps, effective = script strict (header ++ spelling ps) ∧ headerOK header = true ∧
    Covered roles ps ∧ ps.length = 11 ∧ (∀ p ∈ ps, Verified p.plan) ∧
    (sources ps).length = 15 ∧ ∀ c ∈ sources ps, EvalResult c

theorem pass {src header body : String} {ps : List Piece}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (binding : body = spelling ps) (verified : Covered roles ps)
    (count : (sources ps).length = 15) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,ps,congrArg (script strict) (joined.trans (congrArg (header ++ ·) binding)),
    comment,verified,same_count verified,(fun _ mem => every verified mem),
    count,checked_sources verified⟩

end JsProof.Test262.HTMLDDANullish
