import Test262RegExpShieldDelete
import Test262RegExpShieldLoop
import Test262RegExpNameMatchScope

/-! Install both var bindings before deleting any methods. Their
initializers execute separately in the heap current at each statement.
No lexical loop variable can shadow the harness or these names. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShield
open Objects
open TopLevel (Env)
open StringScripts (World)
open RegExpIterator (globalId)
open PrimitiveHome (key)

structure Names where
  subject : String
  replacer : String
  deriving Lean.ToExpr

def beginScript (ns : Names) : Option World := do
  let root ← initial.node globalId
  let a ← (Env.mk root []).declare (.script false) (key ns.subject) .variable
  let b ← a.declare (.script false) (key ns.replacer) .variable
  return initial.setNode globalId b.target

def Began (ns : Names) (h : World) :=
  ∀ strict, ∃ root a b, initial.node globalId = some root ∧
    (Env.mk root []).declare (.script strict) (key ns.subject) .variable = some a ∧
    a.declare (.script strict) (key ns.replacer) .variable = some b ∧
    h = initial.setNode globalId b.target

theorem began (ok : beginScript ns = some h) : Began ns h := by
  unfold beginScript at ok
  obtain ⟨root,old,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,left,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,right,done⟩ := Assign.bind_some_iff.mp more
  cases done
  exact fun _ => ⟨root,a,b,old,left,right,rfl⟩

def write (h : World) (name : String) (v : Objects.Value) : Option World := do
  let root ← h.node globalId
  let e ← (Env.mk root []).assign (.script false) (key name) v
  return h.setNode globalId e.target

def Written (h : World) (name : String) (v : Objects.Value) (t : World) :=
  ∀ strict, ∃ root e, h.node globalId = some root ∧
    (Env.mk root []).assign (.script strict) (key name) v = some e ∧
    t = h.setNode globalId e.target

theorem written (ok : write h name v = some t) : Written h name v t := by
  obtain ⟨root,old,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨e,assignment,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact fun strict => ⟨root,e,old,(RegExpNameMatch.assign_mode _ _ _ strict).trans assignment,rfl⟩

def read (h : World) (name : String) : Option Objects.Value := do
  let root ← h.node globalId
  (Env.mk root []).read (.script false) (key name)

def Seen (h : World) (name : String) (v : Objects.Value) :=
  ∀ strict, ∃ root, h.node globalId = some root ∧
    (Env.mk root []).read (.script strict) (key name) = some v

theorem seen (ok : read h name = some v) : Seen h name v := by
  obtain ⟨root,old,access⟩ := Assign.bind_some_iff.mp ok
  exact fun strict => ⟨root,old,(RegExpNameMatch.read_mode _ _ strict).trans access⟩

structure Prefix where
  names : Names
  deleted : List Target
  count : Nat
  subject : Values.Text
  deriving Lean.ToExpr

def setup (p : Prefix) : Option World := do
  if p.count ≤ 8 then
    let h ← beginScript p.names
    let u ← deletes p.deleted h
    let t ← fill p.count 0 u
    write t p.names.subject (RegExpTemplate.text p.subject)
  else none

structure Prepared (p : Prefix) (h : World) : Prop where
  bound : p.count ≤ 8
  steps : ∃ u v t, Began p.names u ∧ Deleted p.deleted u v ∧ Iterated p.count 0 v t ∧
    Written t p.names.subject (RegExpTemplate.text p.subject) h
  protectedRange : ∀ j, j < p.count → Poisoned h j

theorem prepared (ok : setup p = some h) : Prepared p h := by
  unfold setup at ok
  split at ok
  next small =>
    obtain ⟨u,begun,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,removed,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨t,slots,done⟩ := Assign.bind_some_iff.mp more
    have bound : p.count ≤ Arrays.maxLength := Nat.le_trans small (by decide)
    have steps := iterated bound (Nat.zero_add _) slots
    have put := written done
    refine ⟨small,⟨u,v,t,began begun,deleted removed,steps,put⟩,?_⟩
    intro j less
    obtain ⟨o,g,s,node,slot,trap⟩ := steps.poisoned bound (Nat.zero_le j) less
    obtain ⟨_,_,_,_,eq⟩ := put false
    refine ⟨o,g,s,?_,slot,trap⟩
    rw [eq,Heap.node_setNode_other _ (show 1 ≠ globalId by decide),node]
  next => cases ok

end JsProof.Test262.RegExpShield
