import JModelPipeline
import Test262IteratorFragments

/-!
Staged scripts and ordinary scripts use the same header grammar.
A chunk tree carries the exact input through the machine, including
line breaks and the order of all parsed items.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

open Flow IteratorFragments

inductive Fragments where
  | atom (raw : String)
  | join (left right : Fragments)

def decodeChunks {A : Type} (read : String → Option A) (initial : Bool) :
    Fragments → Plan W Q R (List A × String)
  | .atom raw =>
    match read raw with
    | some stmt => .done ([stmt],IteratorFragments.start initial raw)
    | none => .blocked "invalid fragment"
  | .join left right =>
    (decodeChunks read initial left).bind fun first =>
    (decodeChunks read false right).bind fun second =>
    .done (first.1 ++ second.1,concat first.2 second.2)

variable {A : Type} {read : String → Option A} {initial : Bool}
  {raw : String} {xs : List A} {t : W} {tree : Fragments}

theorem decoded (ran : Runs sys (decodeChunks read initial tree) s (xs,raw) t) :
    Spells read initial xs raw ∧ t = s := by
  induction tree generalizing s t initial xs raw with
  | atom body =>
    rw [decodeChunks] at ran
    cases found : read body with
    | none => rw [found] at ran; cases ran
    | some stmt =>
      rw [found] at ran
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
      cases eq
      exact ⟨.atom _ _ _ found,rfl⟩
  | join left right a b =>
    rw [decodeChunks,Runs.bind_iff] at ran
    obtain ⟨⟨ys,first⟩,u,one,rest⟩ := ran
    obtain ⟨⟨zs,last⟩,v,two,finish⟩ := Runs.bind_iff.mp rest
    obtain ⟨spec,rfl⟩ := a one
    obtain ⟨other,rfl⟩ := b two
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp finish
    cases eq
    exact ⟨.pair spec other,rfl⟩

theorem decoder_complete (grammar : Spells read initial xs raw) :
    ∃ tree, Runs sys (decodeChunks read initial tree) s (xs,raw) s := by
  induction grammar with
  | atom _ body _ parsed =>
    refine ⟨.atom body,?_⟩
    rw [decodeChunks,parsed]
    exact .done
  | pair _ _ left right =>
    obtain ⟨a,first⟩ := left
    obtain ⟨b,last⟩ := right
    refine ⟨.join a b,?_⟩
    rw [decodeChunks]
    exact first.bind (last.bind .done)

theorem fragments_iff :
    (∃ tree, Runs sys (decodeChunks read initial tree) s (xs,raw) s) ↔ Spells read initial xs raw :=
  ⟨fun ⟨_,run⟩ => (decoded run).1,decoder_complete⟩

/-- The parser must group the decoder's actual output, and reassembling
its source must recover the entire body after the authenticated header. -/
def groupedSource {I P : Type} (sys : Flow.System W Q R) (s : W)
    (read : String → Option I) (group : List I → Option P)
    (mode : Bool) (src : String) (observed : P → Prop) : Prop :=
  ∃ pre body tree, src = script mode (pre ++ body) ∧ headerGrammar pre = true ∧
    Flow.wp sys (decodeChunks read true tree)
      (fun result t => t = s ∧ result.2 = body ∧
        ∃ p, group result.1 = some p ∧ observed p) s

theorem grouped_source_iff {I P : Type} {read : String → Option I} {group : List I → Option P}
    {observed : P → Prop} :
    groupedSource sys s read group mode src observed ↔
      ∃ pre body items p, src = script mode (pre ++ body) ∧ headerOK pre = true ∧
        IteratorFragments.Spells read true items body ∧ group items = some p ∧ observed p := by
  constructor
  · rintro ⟨pre,body,tree,eq,h,⟨items,text⟩,t,ran,_,same,p,parsed,result⟩
    change text = body at same
    subst body
    exact ⟨pre,text,items,p,eq,(headerOK_eq pre).trans h,(decoded ran).1,parsed,result⟩
  · rintro ⟨pre,body,items,p,eq,h,spell,parsed,result⟩
    obtain ⟨tree,ran⟩ := decoder_complete (sys := sys) (s := s) spell
    exact ⟨pre,body,tree,eq,(headerOK_eq pre).symm.trans h,
      (items,body),s,ran,rfl,rfl,p,parsed,result⟩

end JsProof.JSCert.Registered.Files
