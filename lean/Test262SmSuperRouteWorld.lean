import Test262SmSuperRouteTrial

/-!
Preserve all allocations in a single heap across five testBase invocations. The existing proxy sees a new construct trap because its handler identity is preserved during the property assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRoute
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Proxies
open SmSuperDispatch (Form)

-- Allocate the two function declarations before the first class.
def top := (FunctionNew.start.allocate {prototype:=some 0}).2
def hoisted := (FunctionNew.ordinary (FunctionNew.ordinary top "testBase" 1).2 "baseFunc" 2).2
def initial := TargetSuper.fresh TargetSuper.origin "base" 2 hoisted
def ordinary := 8
def base := 10

theorem bindings :
    hoisted.node 6 = some (FunctionNew.ordinaryFunction "testBase" 1 5) ∧
    initial.node ordinary = some (FunctionNew.ordinaryFunction "baseFunc" 2 7) ∧
    initial.node base = some (TargetSuper.constructor "base" 2 1 9) :=
  ⟨rfl,rfl,rfl⟩

def handler : Object := {prototype:=some 0}
def wrapped (h : Store) := ((h.allocate handler).2.allocate {}).2
def before (h : Store) : Wrap := ⟨ordinary,h.nodes.length,0⟩
def after (h t : Store) : Wrap := {before h with trap:=t.nodes.length}

theorem live (h t : Store) :
    (wrapped h).node (before h).owner = some handler ∧
    (wrapped h).node (before h).proxy = some {} ∧
    (after h t).proxy = (before h).proxy ∧
    (after h t).links = (before h).links ∧
    (before h).links (wrapped h) (before h).proxy = .live ordinary h.nodes.length := by
  have one : (h.allocate handler).2.nodes.length = h.nodes.length+1 := by
    change (h.nodes ++ [handler]).length = _
    rw [List.length_append];rfl
  have two := (h.allocate handler).2.node_allocate {}
  change (wrapped h).node (h.allocate handler).2.nodes.length = some {} at two
  rw [one] at two
  exact ⟨Heap.allocate_preserves (h.node_allocate handler) _,two,rfl,rfl,isLive ..⟩

def trapObject := GeneratorMeta.fn 1 "" 3
def withTrap (t : Store) := (t.allocate trapObject).2
def install (h t : Store) : Option Store := do
  let some (.normal true,u) := Objects.set deny (withTrap t) (before h).owner
    (key "construct") (.object (after h t).trap) (.object (before h).owner)
    (withTrap t).nodes.length | none
  pure u

def Installed (h t u : Store) :=
  Objects.Set deny (withTrap t) (before h).owner (key "construct")
    (.object (after h t).trap) (.object (before h).owner) (withTrap t).nodes.length (.normal true,u)

theorem install_iff {h t u} : install h t = some u ↔ Installed h t u := by
  unfold install
  constructor
  · intro ok
    cases hit : Objects.set deny (withTrap t) (before h).owner (key "construct")
        (.object (after h t).trap) (.object (before h).owner) (withTrap t).nodes.length with
    | none => rw [hit] at ok;cases ok
    | some pair =>
      rw [hit] at ok
      cases pair with
      | mk c r =>
        cases c with
        | normal b => cases b <;> cases ok;exact Objects.set_iff.mpr hit
        | _ => cases ok
  · intro ok
    rw [Objects.set_iff.mp ok];rfl

def scenarios (p : Program) : Option Store := do
  let h ← testBase p (.ordinary base p.baseCheck) initial
  let sub ← SmSuperSpread.define base h "" 2
  let second ← testBase p (.via (fresh h) base p.middleCheck p.baseCheck) sub
  let third ← testBase p (.ordinary ordinary p.functionCheck) second
  let fourth ← testBase p (.proxy (before third) false p.functionCheck) (wrapped third)
  let changed ← install third fourth
  testBase p (.proxy (after third fourth) true p.functionCheck) changed

def History (p : Program) (t : Store) :=
  ∃ h sub second third fourth changed,
    Tested p (.ordinary base p.baseCheck) initial h ∧
    SmSuperSpread.Defined base h "" 2 sub ∧
    Tested p (.via (fresh h) base p.middleCheck p.baseCheck) sub second ∧
    Tested p (.ordinary ordinary p.functionCheck) second third ∧
    Tested p (.proxy (before third) false p.functionCheck) (wrapped third) fourth ∧
    Installed third fourth changed ∧
    Tested p (.proxy (after third fourth) true p.functionCheck) changed t

theorem scenarios_iff {p t} : scenarios p = some t ↔ History p t := by
  constructor
  · intro ok
    obtain ⟨h,a,ok⟩ := unpack ok
    obtain ⟨sub,b,ok⟩ := unpack ok
    obtain ⟨second,c,ok⟩ := unpack ok
    obtain ⟨third,d,ok⟩ := unpack ok
    obtain ⟨fourth,e,ok⟩ := unpack ok
    obtain ⟨changed,f,g⟩ := unpack ok
    exact ⟨h,sub,second,third,fourth,changed,tested_iff.mp a,SmSuperSpread.define_iff.mp b,
      tested_iff.mp c,tested_iff.mp d,tested_iff.mp e,install_iff.mp f,tested_iff.mp g⟩
  · rintro ⟨_,_,_,_,_,_,a,b,c,d,e,f,g⟩
    exact repack (tested_iff.mpr a) (repack (SmSuperSpread.define_iff.mpr b)
      (repack (tested_iff.mpr c) (repack (tested_iff.mpr d)
        (repack (tested_iff.mpr e) (repack (install_iff.mpr f) (tested_iff.mpr g))))))

end JsProof.Test262.SmSuperRoute
