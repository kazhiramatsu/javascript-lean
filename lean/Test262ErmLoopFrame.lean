import Test262ErmFlow
import Test262UsingAbortedLex

/-!
Loop-local capture. The loop input and the array being appended to are different objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLoop
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmOrder (Method)


open ErmFlow (acquire Registered registered)
open ResourceEffect (lookup ref)

abbrev lex := UsingAborted.lexAll

/-- Only these scalar literals occur. The numeric and string tags are
    intentionally distinct even for the same decimal spelling. -/
inductive Atom where
  | index (n : Nat)
  | text (v : Text)
  deriving Lean.ToExpr, Repr, DecidableEq

def Atom.value : Atom → V
  | .index n => num n
  | .text s => .primitive (.text s)

inductive Header where
  | keys | values | counter
  deriving Lean.ToExpr, Repr, DecidableEq

structure Program where
  header : Header
  afterLoop : Atom
  expected : List Atom
  deriving Lean.ToExpr, Repr

/-- Keep the Promise and object components together when lifting an
    existing indexed-iterator or for-in body to an async block. -/
structure Carry where
  data : Resources.Slots ResourcePromise.Data
  handlers : List Task
  executed : List Task

abbrev Heap := JsProof.Objects.Heap Carry

def store (s : State) : Heap := ⟨s.world.nodes,⟨s.world.extra,s.handlers,s.executed⟩⟩

def resume (h : Heap) : State :=
  { world := ⟨h.nodes,h.extra.data⟩, handlers := h.extra.handlers, executed := h.extra.executed }

theorem exact_store (h : Heap) : store (resume h) = h := rfl

theorem round_trip (s : State) : (resume (store s)).world = s.world ∧
    (resume (store s)).handlers = s.handlers ∧ (resume (store s)).executed = s.executed :=
  ⟨rfl,rfl,rfl⟩

/-- A fresh lexical frame for each iteration, with the unchanged array
    reference captured from the enclosing binding. -/
def frame (env : Env) (v : V) (h : World) : Option Frame := do
  let i ← ref env h "disposed"
  let t ← ErmLocal.frame .async ["i","x","disposed"] h
  let u ← ResourceEffect.assign t "disposed" (.object i)
  let f ← ResourceEffect.assign u "i" v
  guard (ref f.env f.heap "disposed" = some i)
  guard (ResourceEffect.lookup f.env f.heap "i" = some v)
  pure f

structure Bound (env : Env) (v : V) (h : World) (f : Frame) : Prop where
  captured : ∃ i, ref env h "disposed" = some i ∧ ref f.env f.heap "disposed" = some i
  index : Reads f.env.family f.heap f.env.scope "i" v
  fresh : ∃ t u i, ref env h "disposed" = some i ∧ ErmLocal.frame .async ["i","x","disposed"] h = some t ∧
    ResourceEffect.assign t "disposed" (.object i) = some u ∧
    ResourceEffect.assign u "i" v = some f

theorem bound {env v h f} (ok : frame env v h = some f) : Bound env v h f := by
  obtain ⟨i,outer,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,alias,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,binding,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,same,last⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,tail⟩ := Assign.bind_some_iff.mp last
  cases tail
  exact ⟨⟨i,outer,gate.mp same⟩,(ResourceEffect.looked_up (gate.mp read)).2,⟨t,u,i,outer,made,alias,binding⟩⟩

end JsProof.Test262.ErmLoop
