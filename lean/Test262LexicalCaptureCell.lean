import Test262ForOfScopeFresh

/-!
A later lexical declaration reserves the outer x before any statement. The previous closure is absent in that form. An inner var reuses the original outer address. An inner let allocates a fresh cell retained after the block exits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalCapture
open ForOf.Lexical (Atom Address Closure Memory Slot Answer Local load globals sees_own)

inductive Kind where
  | late
  | lexical
  | shared
  deriving Lean.ToExpr, DecidableEq

structure Input where
  kind : Kind
  outer : Atom
  inner : Atom
  deriving Lean.ToExpr

def Input.result (p : Input) :=
  if p.kind = .shared then p.inner else p.outer

def begin (p : Input) (h : Memory) : Memory :=
  match p.kind with
  | .late => {h with outside := .tdz}
  | _ => h.outerWrite p.outer

def before : Closure := ⟨globals,.returning⟩

def capture (kind : Kind) (h : Memory) : Closure :=
  match kind with
  | .shared => ⟨none :: globals,.returning⟩
  | _ => ⟨h.fresh globals false,.returning⟩

def visit (p : Input) (h : Memory) : Memory :=
  match p.kind with
  | .shared => h.outerWrite p.inner
  | _ => h.bind false p.inner

structure Report where
  early : Memory
  stored : Memory
  final : Memory
  outer : Option Closure
  inner : Closure

def run (p : Input) (h : Memory) : Report :=
  let s := begin p h
  let f := if p.kind = .late then none else some before
  let t := visit p s
  let g := capture p.kind s
  let u := if p.kind = .late then t.outerWrite p.outer else t
  ⟨s,t,u,f,g⟩

def address (f : Closure) := AsyncNamedScope.get (none :: f.env)

def readFirst (r : Report) :=
  match r.outer with
  | none => load r.final globals
  | some f => f.invoke r.final

theorem timing (p h) :
    let r := run p h
    load r.early globals = (if p.kind = .late then some .referenceError else some (.normal p.outer)) ∧
    load r.stored globals = (if p.kind = .late then some .referenceError else some (.normal p.result)) ∧
    load r.final globals = some (.normal p.result) ∧ readFirst r = some (.normal p.result) := by
  obtain ⟨kind,x,y⟩ := p
  cases kind <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem bound (p h) :
    let r := run p h
    r.outer = (if p.kind = .late then none else some before) ∧
    address before = some .outer ∧
    address r.inner = (if p.kind = .shared then some .outer else some (.iteration h.locals.length)) := by
  obtain ⟨kind,x,y⟩ := p
  cases kind <;> exact ⟨rfl,rfl,rfl⟩

theorem at_capture (p h) :
    (run p h).inner.invoke (run p h).stored = some (.normal p.inner) := by
  obtain ⟨kind,x,y⟩ := p
  cases kind with
  | shared => rfl
  | late | lexical => exact sees_own _ _ _ _ [] _

theorem after_scope (p h) :
    (run p h).inner.invoke (run p h).final = some (.normal p.inner) := by
  obtain ⟨kind,x,y⟩ := p
  cases kind with
  | shared => rfl
  | late | lexical => exact sees_own _ _ _ _ [] _

def alter (h : Memory) (later : List Local) (v : Atom) : Memory :=
  ⟨.initialized v,h.locals ++ later⟩

theorem changed (p h later v) :
    let r := run p h
    let t := alter r.final later v
    before.invoke t = some (.normal v) ∧
    r.inner.invoke t = some (.normal (if p.kind = .shared then v else p.inner)) := by
  refine ⟨rfl,?_⟩
  obtain ⟨kind,x,y⟩ := p
  cases kind with
  | shared => rfl
  | late | lexical =>
    change (Closure.mk (h.fresh globals false) .returning).invoke
      ⟨.initialized v,(h.locals ++ [⟨y,false⟩]) ++ later⟩ = some (.normal y)
    rw [List.append_assoc]
    exact sees_own _ _ _ _ later _

end JsProof.Test262.LexicalCapture
