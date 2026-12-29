import Test262IteratorProxyMapEnter
import Test262IteratorEager
import ObjectArrayJoinTrace

/-! A try statement checks the caught value only when the request
throws. The log is joined from its final ordinary array contents. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyMap
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response)
open IteratorTrap (Graph)
open Iteration.Helper (Request)

structure Command where
  op : Request
  caught : Option Text
  deriving Repr, Lean.ToExpr

structure Program where
  target : Target
  body : Body
  commands : List Command
  separator : Text
  goal : Text
  deriving Repr, Lean.ToExpr

def catches (q : Command) : Objects.Completion V → Bool
  | .normal _ => true
  | .throwValue v => q.caught.any (fun s => Properties.same v (.primitive (.text s)))
  | .typeError => false

def Handled (q : Command) : Objects.Completion V → Prop
  | .normal _ => True
  | .throwValue v => ∃ text, q.caught = some text ∧ v = .primitive (.text text)
  | .typeError => False

theorem handled {q tag} (ok : catches q tag = true) : Handled q tag := by
  cases tag with
  | normal => trivial
  | typeError => cases ok
  | throwValue v =>
    rw [catches] at ok
    cases c : q.caught with
    | none => rw [c] at ok; cases ok
    | some s =>
      rw [c] at ok
      exact ⟨s,c,(Properties.same_iff _ _).mp ok⟩

def drive (g : Graph) (b : Body) (id : ObjectId) : Memory → List Command → Option Memory
  | h,[] => some h
  | h,q::qs => do
    let (tag,t) ← request g b id h q.op
    guard (catches q tag)
    drive g b id t qs

inductive Steps (g : Graph) (b : Body) (id : ObjectId) : Memory → List Command → Memory → Prop where
  | nil : Steps g b id h [] h
  | cons {q : Command} {tag h t u qs} :
      Requested g b id h q.op (tag,t) → Handled q tag →
      Steps g b id t qs u → Steps g b id h (q :: qs) u

theorem steps {g b id h qs u} (ok : drive g b id h qs = some u) : Steps g b id h qs u := by
  induction qs generalizing h with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    rw [drive] at ok
    obtain ⟨⟨tag,t⟩,asked,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp rest
    exact .cons (requested asked) (handled (guarded test)) (ih done)

def joined (h : Memory) (log : ObjectId) (sep : Text) : Option Text := do
  let xs ← IteratorStream.readArray h log
  let words ← xs.mapM IteratorEager.toText
  let text := ArrayJoin.render sep 0 [] words
  guard (decide (text.length ≤ 9007199254740991))
  return text

def Joined (h : Memory) (log : ObjectId) (sep goal : Text) :=
  ∃ xs words, IteratorStream.readArray h log = some xs ∧
    xs.mapM IteratorEager.toText = some words ∧ ArrayJoin.render sep 0 [] words = goal ∧
    goal.length ≤ 9007199254740991

theorem joined_ok {h log sep goal} (ok : joined h log sep = some goal) : Joined h log sep goal := by
  obtain ⟨xs,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨words,cast,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,length,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨xs,words,read,cast,rfl,of_decide_eq_true (guarded length)⟩

def execute (p : Program) : Option Text := do
  let (g,h) ← setup p.target
  let (q,id,t) ← prepare g p.body h
  let u ← drive q p.body id t p.commands
  joined u g.relay.log p.separator

def check (p : Program) := decide (execute p = some p.goal)

def Verified (p : Program) :=
  ∃ g h q id t u, Started p.target g h ∧ Prepared g p.body h q id t ∧
    Steps q p.body id t p.commands u ∧ Joined u g.relay.log p.separator p.goal

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have ran : execute p = some p.goal := of_decide_eq_true ok
  unfold execute at ran
  obtain ⟨⟨g,h⟩,first,rest⟩ := Assign.bind_some_iff.mp ran
  obtain ⟨⟨q,id,t⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,done,log⟩ := Assign.bind_some_iff.mp rest
  exact ⟨g,h,q,id,t,u,started first,prepared second,steps done,joined_ok log⟩

end JsProof.Test262.IteratorProxyMap
