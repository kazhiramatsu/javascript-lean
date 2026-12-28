import Test262FunctionResolutionLast

/-!
Semantics of early calls, the last declaration, late initializer effects, a method assigned by identity, and private self-bindings. The represented call bodies are constant and do not inspect this.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionResolution
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter setup declare invoke bodyAt World Closure)
open VariableGlobal (value global store erase world)
open VariableHoist (populate allocate reserve)

def string (s : Text) : V := .primitive (.text s)

def assign (h : World) (name : String) (v : V) : Option World := do
  let g ← LexicalDynamic.put h.extra.globals (key name) v
  pure {h with extra := {h.extra with globals := g}}

def defined (h : World) (name : String) : Option V := do
  let i ← Last.resolve h name
  let _ ← bodyAt i h.extra.functions
  pure (str "function")

def installed (strict : Bool) (name : String) (x : V) : World :=
  let (_,h) := declare (FunctionNew.base {}) name ⟨.constant x,strict,[]⟩
  {h with extra := {h.extra with globals := store name (.object 5)}}

namespace Repeated

def run (strict : Bool) (v w : V) : Option (List V) := do
  let h ← Last.create strict "__func" [("__func",v),("__func",w)] []
  let saved ← Last.resolve h "__func"
  let a ← Last.call h "__func"
  -- No second allocation while evaluating the second declaration.
  let b ← Last.call h "__func"
  pure [flag (saved == (← Last.resolve h "__func")),a,b]

theorem twice (strict v w) :
    run strict v w = some [flag true,w,w] := rfl

def oldCall (strict : Bool) (ds : List (String × V)) : Option V := do
  let h ← Last.create strict "__func" ds []
  Last.call h "__func"

theorem earlier (strict before v) :
    oldCall strict (before ++ [("__func",v)]) = some v := by
  obtain ⟨_,created,_,_,_,called⟩ := Last.survives (Last.last "__func" v before) strict []
  exact repack created called

def twoCalls (strict : Bool) (v w : V) : Option (List V) := do
  let h ← Last.create strict "__func" [("__func",v),("__func",w)] []
  let a ← Last.call h "__func"
  let b ← Last.call h "__func"
  pure [a,b]

theorem both (strict v w) : twoCalls strict v w = some [w,w] := rfl

end Repeated

namespace Expression

def initial : World := FunctionNew.base {globals := global "__func"}

def attempt (h : World) : Option (Objects.Completion V) := do
  match ← value h.extra.globals (.name "__func") with
  | .primitive .undef => pure .typeError
  | .object i => pure (.normal (← invoke h i []))
  | _ => none

def install (strict named : Bool) (x : V) (h : World) : Option World := do
  let env := if named then [("__func",Objects.Value.object (h.nodes.length+1))] else []
  let (i,t) := declare h "__func" ⟨.constant x,strict,env⟩
  assign t "__func" (.object i)

def run (strict named : Bool) (x y : V) : Option (List V) := do
  let .typeError ← attempt initial | none
  let t ← install strict named x initial
  let .normal a ← attempt t | none
  let u ← install strict named y t
  let .normal b ← attempt u | none
  pure [flag true,a,b]

theorem changes (strict named x y) :
    attempt initial = some .typeError ∧
    (∃ t u, install strict named x initial = some t ∧ install strict named y t = some u ∧
      Last.resolve t "__func" = some 5 ∧ Last.resolve u "__func" = some 7 ∧
      invoke u 5 [] = some x ∧ invoke u 7 [] = some y) ∧
    run strict named x y = some [flag true,x,y] := by
  cases named <;> exact ⟨rfl,⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

def named (strict : Bool) (n : Nat) :=
  let (_,t) := declare initial "__exp__func" ⟨.constant (num n),strict,[("__exp__func",.object 5)]⟩
  assign t "__func" (.object 5)

def privateResult (strict : Bool) (n : Nat) : Option (List V) := do
  let h ← named strict n
  guard ((h.extra.globals.own (key "__exp__func")).isNone)
  pure [← defined h "__func",str "undefined"]

theorem hidden (strict n) :
    (∃ t c, named strict n = some t ∧ t.extra.globals.own (key "__exp__func") = none ∧
      bodyAt 5 t.extra.functions = some c ∧ FunctionReturn.fetch "__exp__func" c.captured = some (.object 5)) ∧
    privateResult strict n = some [str "function",str "undefined"] :=
  ⟨⟨_,_,rfl,rfl,rfl,rfl⟩,rfl⟩

end Expression

namespace Override

def globalRun (strict : Bool) (x : V) : Option (List V) := do
  let h ← Last.create strict "__decl" [("__decl",num 1)] [key "__decl"]
  let kind ← defined h "__decl"
  let t ← assign h "__decl" x
  pure [kind,← value t.extra.globals (.name "__decl")]

def localRun (strict : Bool) (x : V) : Option (List V) := do
  let v ← Last.select "__decl" [("__decl",num 1)]
  let (i,h) := declare (FunctionNew.base {}) "__decl" ⟨.constant v,strict,[]⟩
  let f := (enter strict [] []).assign "__decl" (.object i)
  let .object j ← f.get "__decl" | none
  let _ ← bodyAt j h.extra.functions
  let g := f.assign "__decl" x
  guard ((h.extra.globals.own (key "__decl")).isNone)
  pure [str "function",← g.get "__decl"]

theorem overwrite (strict x) :
    globalRun strict x = some [str "function",x] ∧
    localRun strict x = some [str "function",x] := ⟨rfl,rfl⟩

end Override

namespace Method

def stored (strict : Bool) (x : V) : Option World := do
  let h := installed strict "__ziggy__func" x
  let (i,t) := h.allocate {prototype := some 0}
  let fn ← value t.extra.globals (.name "__ziggy__func")
  FunctionReturn.putAt t i "ziggy" fn

def run (strict : Bool) (x : V) : Option (List V) := do
  let t ← stored strict x
  let .object i ← FunctionReturn.readAt t 6 "ziggy" | none
  let _ ← bodyAt i t.extra.functions
  pure [str "function",← invoke t i []]

theorem identity (strict x) :
    (∃ t, stored strict x = some t ∧ Last.resolve t "__ziggy__func" = some 5 ∧
      FunctionReturn.readAt t 6 "ziggy" = some (.object 5)) ∧
    run strict x = some [str "function",x] :=
  ⟨⟨_,rfl,rfl,rfl⟩,rfl⟩

end Method

end JsProof.Test262.FunctionResolution
