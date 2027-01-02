import JSourceCallPositionMarks

/-!
Convert the four token indices to UTF-8 byte offsets on the same file.
The half-open call range includes its argument list, zero arguments
included. The path remains recoverable from the leading byte.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallOrder (atPath)
variable {doc : Document} {m s t : Site}

def locate (doc : Document) (path : List Nat) : Option Site := do
  let some (.call p args) := atPath doc.tree path | none
  let slots := marks doc.tree path p args
  some ⟨← byte doc slots.opening,← byte doc slots.keyword,
    ← byte doc slots.arguments,← byte doc slots.closing⟩

structure Located (source : String) (doc : Document) (m s : Site) : Prop where
  opening : Anchor source doc m.opening .lp s.opening
  keyword : Anchor source doc m.keyword .function s.keyword
  arguments : Anchor source doc m.arguments .lp s.arguments
  closing : Anchor source doc m.closing .rp s.closing

theorem Located.order (h : Located source doc m s) (ready : Indexed source doc)
    (seq : m.Ordered) : s.Ordered :=
  ⟨ready.ordered seq.1 h.opening h.keyword,ready.ordered seq.2.1 h.keyword h.arguments,
    ready.ordered seq.2.2 h.arguments h.closing⟩

theorem Located.stop (h : Located source doc m s) : s.stop ≤ source.utf8ByteSize :=
  h.closing.bound

theorem Located.result (found : atPath doc.tree path = some (.call p args))
    (h : Located source doc (marks doc.tree path p args) s) : locate doc path = some s := by
  rw [locate,found]
  simp only [h.opening.position,h.keyword.position,h.arguments.position,h.closing.position]
  rfl

theorem Indexed.exists_site (h : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args)) :
    ∃ s, locate doc path = some s ∧ Located source doc (marks doc.tree path p args) s := by
  have marked := marks_exact found
  obtain ⟨op,a⟩ := h.anchor marked.opening
  obtain ⟨fn,b⟩ := h.anchor marked.keyword
  obtain ⟨argsAt,c⟩ := h.anchor marked.arguments
  obtain ⟨close,d⟩ := h.anchor marked.closing
  have seen : Located source doc (marks doc.tree path p args) ⟨op,fn,argsAt,close⟩ :=
    ⟨a,b,c,d⟩
  exact ⟨_,seen.result found,seen⟩

theorem locate_iff (h : Indexed source doc) :
    locate doc path = some s ↔ ∃ p args, atPath doc.tree path = some (.call p args) ∧
      Located source doc (marks doc.tree path p args) s := by
  constructor
  · intro ran
    cases found : atPath doc.tree path with
    | none => rw [locate,found] at ran; cases ran
    | some q =>
      cases q with
      | input => rw [locate,found] at ran; cases ran
      | call p args =>
        obtain ⟨t,res,ok⟩ := h.exists_site found
        cases Option.some.inj (res.symm.trans ran)
        exact ⟨p,args,rfl,ok⟩
  · exact fun ⟨_,_,found,ok⟩ => ok.result found

theorem Indexed.same_index (h : Indexed source doc) (first : Anchor source doc i k a)
    (second : Anchor source doc j l b) (eq : a = b) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|rfl|gt
  · exact False.elim (Nat.ne_of_lt (h.ordered lt first second) eq)
  · rfl
  · exact False.elim (Nat.ne_of_lt (h.ordered gt second first) eq.symm)

theorem locate_injective (h : Indexed source doc)
    (left : locate doc path = some s) (right : locate doc alt = some t)
    (eq : s.opening = t.opening) : path = alt := by
  obtain ⟨_,_,one,a⟩ := (locate_iff h).mp left
  obtain ⟨_,_,two,b⟩ := (locate_iff h).mp right
  exact starts_injective one two (h.same_index a.opening b.opening eq)

theorem keyword_injective (h : Indexed source doc)
    (left : locate doc path = some s) (right : locate doc alt = some t)
    (eq : s.keyword = t.keyword) : path = alt := by
  obtain ⟨_,_,one,a⟩ := (locate_iff h).mp left
  obtain ⟨_,_,two,b⟩ := (locate_iff h).mp right
  exact starts_injective one two (Nat.succ.inj (h.same_index a.keyword b.keyword eq))

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.Located.order
#print axioms JsProof.JSCert.Source.CallPosition.Located.stop
#print axioms JsProof.JSCert.Source.CallPosition.Located.result
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.exists_site
#print axioms JsProof.JSCert.Source.CallPosition.locate_iff
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.same_index
#print axioms JsProof.JSCert.Source.CallPosition.locate_injective
#print axioms JsProof.JSCert.Source.CallPosition.keyword_injective
