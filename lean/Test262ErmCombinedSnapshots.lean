import Test262ErmCombinedRun

/-!
Only objects and function marks need a concrete spelling in these successful examples. Each boundary equality checks the complete World, including inherited stack slots, queues and all function-valued maps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmCombined
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFlow (acquire Registered registered)
open ResourceEffect (callback ref)
open UsingRun (Ticket)
open ErmLoop (Header Atom)
open ErmSync (log compare)


structure Image where
  nodes : List Object
  functions : List ObjectId
  deriving Lean.ToExpr

def project (h : World) : Image := ⟨h.nodes,h.extra.store.functions⟩

def Image.world (x : Image) : World :=
  let slot := ErmSync.realm.extra
  ⟨x.nodes,{slot with store := {slot.store with functions := x.functions}}⟩

structure Samples where
  tokens : Tokens
  p : Program
  a : Image
  b : Image
  c : Image
  d : Image
  e : Image
  f : Image
  g : Image
  i : Image
  t : Image
  deriving Lean.ToExpr

def samples (ts : Tokens) (p : Program) : Option Samples := do
  let a ← block p.block ErmSync.realm
  let b ← cycle p.counting a
  let c ← cycle p.keys b
  let d ← cycle p.elements c
  let e ← body p.body d
  let f ← generator p.generator e
  let g ← staticBlock p.staticBody f
  let i ← derivedBody p.base g
  let t ← absent p.absent i
  pure ⟨ts,p,project a,project b,project c,project d,project e,project f,project g,project i,project t⟩

theorem checked (s : Samples)
    (first : block s.p.block ErmSync.realm = some s.a.world)
    (second : cycle s.p.counting s.a.world = some s.b.world)
    (third : cycle s.p.keys s.b.world = some s.c.world)
    (fourth : cycle s.p.elements s.c.world = some s.d.world)
    (fifth : body s.p.body s.d.world = some s.e.world)
    (sixth : generator s.p.generator s.e.world = some s.f.world)
    (seventh : staticBlock s.p.staticBody s.f.world = some s.g.world)
    (eighth : derivedBody s.p.base s.g.world = some s.i.world)
    (last : absent s.p.absent s.i.world = some s.t.world) :
    approved s.p = true := by
  unfold approved run
  rw [first]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [second]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [third]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [fourth]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [fifth]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sixth]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [seventh]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [eighth]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [last]
  rfl

end JsProof.Test262.ErmCombined
