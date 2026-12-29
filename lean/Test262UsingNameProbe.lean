import Test262UsingNameForm
import Test262PropertyHelper

/-!
Observe all negative and positive names. A helper probe performs its own sloppy assignment and readback, followed by a permanent delete. The lookup remains unaffected by inherited properties because the function starts with its own data descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open ResourceStack (load Reads load_iff)
open FunctionMetadata (textValue)

def different (f : Frame) (xs : List Bound) : List String → List Text → Option Unit
  | [],[] => some ()
  | n::ns,v::vs => do
    let id ← locate xs n
    let actual ← load f.env.family f.heap id "name"
    guard (actual ≠ textValue v)
    different f xs ns vs
  | _,_ => none

inductive Different (f : Frame) (xs : List Bound) : List String → List Text → Prop where
  | done : Different f xs [] []
  | next {id : ObjectId} : locate xs n = some id → Reads f.env.family f.heap id "name" actual →
      actual ≠ textValue v → Different f xs ns vs → Different f xs (n::ns) (v::vs)

theorem differs {f xs ns vs} (ok : different f xs ns vs = some ()) : Different f xs ns vs := by
  induction ns generalizing vs with
  | nil => cases vs <;> cases ok; exact .done
  | cons n ns ih =>
    cases vs with
    | nil => cases ok
    | cons v vs =>
      obtain ⟨id,site,rest⟩ := unpack ok
      obtain ⟨actual,read,rest⟩ := unpack rest
      obtain ⟨_,ne,last⟩ := unpack rest
      exact .next site (load_iff.mp read) (gate.mp ne) (ih last)

def trial (x : V) := if x = str "unlikelyValue" then str "unlikelyValue2" else str "unlikelyValue"

theorem distinct (x : V) : x ≠ trial x := by
  unfold trial
  split
  · subst x;intro h;cases h
  · assumption

theorem property {h : World} {i : ObjectId} {o : Object} {x : V}
    (node : h.node i = some o)
    (hit : o.own (key "name") = some (.data x false false true))
    (call : Calls (Resources.Slots ResourcePromise.Data)) :
    Properties.Probed call h i (key "name") x (trial x) false
      (h.setNode i (o.erase (key "name"))) := by
  have seen : Get call h i (key "name") (.object i) 1 (.normal x,h) :=
    ⟨_,.own node hit,.data⟩
  have mismatch : Properties.same x (trial x) = false :=
    Bool.eq_false_iff.mpr (fun eq => distinct _ ((Properties.same_iff _ _).mp eq))
  have write : Properties.WriteProbe call h i (key "name") x (trial x) false h :=
    ⟨h,x,⟨_,.own node hit,.readonly⟩,seen,mismatch,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨removed,final,gone⟩ := Properties.delete_present node hit rfl
  exact ⟨o,h,o,_,node,hit,seen,Properties.hidden node hit,write,node,hit,removed,final,gone⟩

def probe (p : Program) (f : Frame) (xs : List Bound) : Option World := do
  different f xs p.form.negative p.opposite
  let i ← locate xs p.form.focus
  let expected := textValue p.expected
  guard (load f.env.family f.heap i "name" = some expected)
  let o ← f.heap.node i
  guard (o.own (key "name") = some (.data expected false false true))
  return f.heap.setNode i (o.erase (key "name"))

def Probed (p : Program) (f : Frame) (xs : List Bound) (h : World) : Prop :=
  Different f xs p.form.negative p.opposite ∧
  ∃ i, locate xs p.form.focus = some i ∧
    Reads f.env.family f.heap i "name" (textValue p.expected) ∧
    ∀ call, Properties.Probed call f.heap i (key "name") (textValue p.expected)
      (trial (textValue p.expected)) false h

theorem probed {p f xs h} (ok : probe p f xs = some h) : Probed p f xs h := by
  obtain ⟨⟨⟩,ne,rest⟩ := unpack ok
  obtain ⟨id,site,rest⟩ := unpack rest
  obtain ⟨_,read,rest⟩ := unpack rest
  obtain ⟨o,node,rest⟩ := unpack rest
  obtain ⟨_,hit,last⟩ := unpack rest
  cases last
  exact ⟨differs ne,id,site,load_iff.mp (gate.mp read),property node (gate.mp hit)⟩

end JsProof.Test262.UsingName
