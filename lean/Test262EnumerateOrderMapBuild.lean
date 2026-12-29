import ObjectOwnDescriptorsOrder
import Test262EnumerateOwnCollect

/-! Allocate and populate an ordinary object. For the RegExp case,
the only initial own property is the standard lastIndex field. The
projection excludes keys with unmodeled inherited setters. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.EnumerateOrderMap
open Objects Values DescriptorScripts

structure Block where
  regexp : Bool
  writes : List (Key × DescriptorScripts.Scalar)
  key : Key
  literal : DescriptorScripts.Expr
  expected : List Key
  deriving Repr, Lean.ToExpr

abbrev Program := List Block

def lastIndex := Key.string (Assignments.ascii "lastIndex")
def start (regexp : Bool) : Store :=
  let obj := if regexp then
      Object.put {prototype := some 1} lastIndex (.data (.primitive (.number .posZero)) true false false)
    else normalObject
  ⟨[{},normalObject,obj],{}⟩

def put (h : Store) (k : Key) (s : DescriptorScripts.Scalar) : Option Store := do
  let v ← scalarValue s
  let (.normal true,t) ← Objects.set DescriptorScripts.invoke h 2 k v (.object 2) h.nodes.length | none
  return t

def writes : Store → List (Key × DescriptorScripts.Scalar) → Option Store
  | h,[] => some h
  | h,(k,v)::xs => do writes (← put h k v) xs

inductive Writes : Store → List (Key × DescriptorScripts.Scalar) → Store → Prop where
  | done : Writes h [] h
  | step : scalarValue s = some v →
      Objects.Set DescriptorScripts.invoke h 2 k v (.object 2) h.nodes.length (.normal true,t) →
      Writes t xs u → Writes h ((k,s)::xs) u

theorem written {h xs t} (ok : writes h xs = some t) : Writes h xs t := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons item xs ih =>
    obtain ⟨k,s⟩ := item
    rw [writes] at ok
    obtain ⟨u,one,rest⟩ := Assign.bind_some_iff.mp ok
    unfold put at one
    obtain ⟨v,scalar,run⟩ := Assign.bind_some_iff.mp one
    obtain ⟨⟨out,mid⟩,set,last⟩ := Assign.bind_some_iff.mp run
    cases out with
    | normal b =>
      cases b
      · cases last
      cases last
      exact .step scalar (set_iff.mpr set) (ih rest)
    | _ => cases last

def build (p : Block) : Option (Object × Store) := do
  let h ← writes (start p.regexp) p.writes
  let (attrs,t) ← checkValue h p.literal
  let (.normal fields,u) ← Objects.Properties.toDescriptor hooks t t.nodes.length attrs | none
  let o ← u.node 2
  let _ ← o.own p.key
  guard (decide o.creationOrder.Nodup)
  let b ← Objects.Properties.define o p.key fields
  return (b,u.setNode 2 b)

def Built (p : Block) (b : Object) (s : Store) :=
  ∃ h attrs t fields u o, Writes (start p.regexp) p.writes h ∧
    checkValue h p.literal = some (attrs,t) ∧
    Objects.Properties.toDescriptor hooks t t.nodes.length attrs = some (.normal fields,u) ∧
    u.node 2 = some o ∧ Objects.Properties.Applied o p.key fields b ∧
    b.ownKeys = o.ownKeys ∧ b.Unique ∧ s = u.setNode 2 b ∧ s.node 2 = some b

theorem built {p b s} (ok : build p = some (b,s)) : Built p b s := by
  unfold build at ok
  obtain ⟨h,made,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨attrs,t⟩,literal,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨out,u⟩,convert,more⟩ := Assign.bind_some_iff.mp more
  cases out with
  | normal fields =>
    obtain ⟨o,node,next⟩ := Assign.bind_some_iff.mp more
    obtain ⟨d,own,next⟩ := Assign.bind_some_iff.mp next
    obtain ⟨unique,next⟩ := guard_then.mp next
    obtain ⟨after,done,last⟩ := Assign.bind_some_iff.mp next
    have clean : o.creationOrder.Nodup := of_decide_eq_true unique
    have applied := Objects.Properties.define_iff.mp done
    cases last
    exact ⟨h,attrs,t,fields,u,o,written made,literal,convert,node,applied,
      OwnDescriptors.existing own applied,applied.distinct clean,
      rfl,Heap.node_setNode node _⟩
  | _ => cases more

theorem Built.unique {p b s} (made : Built p b s) : b.Unique := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := made
  exact ok

end JsProof.Test262.EnumerateOrderMap
