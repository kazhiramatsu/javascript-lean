import Test262SmClassStashRead

/-!
Both escaping closures are written before GetThisBinding fails at constructor fallthrough. They remain reachable after this error and after the second failure through the reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStash
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)

open SmClassEval (Activation Leaf execute rejectThis instanceObj create bound bindNow)
open Classes.Derived (lower)
open SmClassArrow (Code Closure Live Invoked save call read denied early late)

open Classes.Derived (ctor proto)
open SmClassArrow (saved)

-- Separate projections for the two saved functions and for one outer
-- undefined-or-object cell. All three declarations precede both classes.
def entry (p : Program) : Activation :=
  let (a,t) := install intrinsic (some p.parent) functionPrototype (some objectPrototype)
  let (b,u) := install t (some p.child) a.ctor (some a.proto)
  ⟨({env:=u,parent:=some a,child:=b}: State).note .enter,HarnessSelf.initial⟩

theorem links (p : Program) :
    let s := entry p
    s.frame.env.h.node 4 = some (ctor functionPrototype 5) ∧
    s.frame.env.h.node 5 = some (proto (some objectPrototype) 4) ∧
    s.frame.env.h.node 6 = some (ctor 4 7) ∧
    s.frame.env.h.node 7 = some (proto (some 5) 6) ∧
    s.frame.child.ctor = 6 ∧ s.frame.child.proto = 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def first (p : Program) := save (entry p) p.superArrow .construct
def second (p : Program) := save (first p).2 p.thisArrow .read
def superArrow (p : Program) := (first p).1
def thisArrow (p : Program) := (second p).1
def inside (p : Program) := (second p).2

def escaped (p : Program) : Activation :=
  {inside p with errors:=next .reference (inside p).errors}

def unbound (p : Program) := denied (escaped p)

structure Captures (p : Program) (s : Activation) : Prop where
  first : Live (superArrow p) s
  second : Live (thisArrow p) s

theorem captured {p} (ok : eligible p = true) :
    Captures p (inside p) ∧ (superArrow p).id ≠ (thisArrow p).id ∧
    (superArrow p).home = (thisArrow p).home ∧ (inside p).frame.self = none := by
  have a := (saved (entry p) p.superArrow .construct).1
  have b := (saved (first p).2 p.thisArrow .read).1
  exact ⟨⟨a.alongside (fields ok).1 .read,b⟩,a.distinct _ _,rfl,rfl⟩

-- An abrupt constructor does not erase assignments to outer bindings.
structure Failed (p : Program) : Prop where
  before : Captures p (inside p)
  finish : Classes.Derived.finish (inside p).frame.self .normal = .exception .uninitialized
  check : Checked .reference (inside p).errors (escaped p).errors
  retained : (escaped p).frame = (inside p).frame
  available : Captures p (escaped p)

theorem failed {p} (ok : eligible p = true) : Failed p := by
  have cs := (captured ok).1
  have a := cs.first
  have b := cs.second
  exact ⟨cs,rfl,SmIntrinsicError.initial.checked .reference,rfl,
    ⟨⟨a.frame,a.slot,a.allocated⟩,⟨b.frame,b.slot,b.allocated⟩⟩⟩

theorem Failed.probe {p} (ok : Failed p) (impl : SmClassArrow.Super) :
    Invoked impl (thisArrow p) (escaped p)
      (.thrown (.object (escaped p).errors.nodes.length)) (unbound p) ∧
    Checked .reference (escaped p).errors (unbound p).errors ∧
    Captures p (unbound p) ∧ (unbound p).frame.self = none := by
  have a := ok.available.first
  have early := SmClassArrow.early ok.available.second rfl rfl
    (SmIntrinsicError.initial.after .reference) impl
  exact ⟨early.1,early.2.1,⟨⟨a.frame,a.slot,a.allocated⟩,early.2.2.1⟩,early.2.2.2⟩

end JsProof.Test262.SmClassStash
