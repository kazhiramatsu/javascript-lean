import Test262FunctionAliasCopy

/-!
An escaping object may itself retain the receiver as a field. A named function expression receives a distinct inner name environment and leaves no corresponding global binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAlias
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)
open FunctionReturn (World State Frame enter Env setup putAt readAt create initial)

namespace Slot

open FunctionNew

def context (shared : Bool) : World :=
  setup "__FACTORY" 0 {globals := if shared then Copy.createGlobal {} "obj" .undef else {}}

def bind (shared : Bool) (f : Frame) (h : World) (obj : ObjectId) : Option (Frame × World) := do
  if shared then
    let g ← Copy.set f.strict h.extra.globals "obj" (.object obj)
    pure (f,{h with extra := {h.extra with globals := g}})
  else pure (f.assign "obj" (.object obj), h)

def localOrGlobal (f : Frame) (h : World) := f.get "obj" <|> Copy.get h.extra.globals "obj"

def body (strict shared : Bool) (x y : V) : Base.Body State :=
  Base.returned fun i h => do
    let f := enter strict [] []
    let f := if shared then f else f.assign "obj" .undef
    let a ← putAt h i "prop" x
    let (j,b) := a.allocate {prototype := some 0}
    let (f,t) ← bind shared f b j
    let .object target ← localOrGlobal f t | none
    let u ← putAt t target "prop" y
    let h ← putAt u target "slot" (.object i)
    pure (.returned (← localOrGlobal f h),h)

def returned (shared : Bool) (x y : V) :=
  let h := dataAt (initial (context shared)) 6 "prop" x true
  let t := (h.allocate {prototype := some 0}).2
  let u := if shared then {t with extra := {t.extra with globals := Copy.createGlobal {} "obj" (.object 7)}} else t
  dataAt (dataAt u 7 "prop" y true) 7 "slot" (.object 6) true

def run (strict shared : Bool) (x y : V) : Option (List V) := do
  let (.normal (.object j),t) ← create (context shared) (body strict shared x y) | none
  let external ← match Copy.get t.extra.globals "obj" with
    | none => some (str "undefined")
    | some (.object i) => readAt t i "prop"
    | _ => none
  let a ← readAt t j "prop"
  let .object receiver ← readAt t j "slot" | none
  pure [external,a,← readAt t receiver "prop"]

theorem retained (strict shared x y) :
    let h := context shared
    let t := returned shared x y
    Base.Constructed FunctionReturn.reject (body strict shared x y) 0 5 1 h (.normal (.object 7),t) ∧
    readAt t 7 "slot" = some (.object 6) ∧ readAt t 6 "prop" = some x ∧
    readAt t 7 "prop" = some y ∧
    Objects.Lineage.contains t 6 4 = some true ∧ Objects.Lineage.contains t 7 4 = some false ∧
    t.extra.globals.own (key "obj") =
      (if shared then some (.data (.object 7) true true false) else none) ∧
    run strict shared x y = some [if shared then y else str "undefined",y,x] := by
  cases strict <;> cases shared <;> exact ⟨Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Slot

namespace PrivateName

open FunctionNew

inductive Kind
  | constant (n : Nat)
  | parameter (n : Nat)
  | replacement
  deriving Lean.ToExpr

def Kind.names : Kind → List String
  | .constant _ => []
  | _ => ["arg"]

def Kind.args : Kind → List V
  | .constant _ => []
  | .parameter n => [num n]
  | .replacement => [num 5]

def realm (k : Kind) := setup "__func" k.names.length
def captured (strict : Bool) (k : Kind) :=
  enter strict k.names k.args [("__func",.object 5)]

def body (strict : Bool) (k : Kind) : Base.Body State :=
  Base.returned fun i h => do
    let f := captured strict k
    let x ← match k with
      | .constant n => pure (num n)
      | _ => f.get "arg"
    let a ← putAt h i "prop" x
    match k with
    | .replacement =>
      let w ← LexicalInit.plusOne (← f.get "arg")
      let f := f.assign "arg" w
      let (j,t) := a.allocate {prototype := some 0,properties := [(key "feat",.fresh (← f.get "arg"))]}
      pure (.returned (.object j),t)
    | _ => pure (.normal (some x),a)

def original (k : Kind) (n : Nat) := dataAt (initial (realm k)) 6 "prop" (num n) true
def alternate := ((original .replacement 5).allocate
  {prototype := some 0,properties := [(key "feat",.fresh (num 6))]}).2

theorem five : LexicalInit.plusOne (num 5) = some (num 6) := by kernel_rfl

theorem private_scope (strict k) :
    (captured strict k).get "__func" = some (.object 5) ∧
    (realm k).extra.globals.own (key "__func") = none := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem original_returns (strict n) :
    create (realm (.constant n)) (body strict (.constant n)) =
      some (.normal (.object 6),original (.constant n) n) ∧
    create (realm (.parameter n)) (body strict (.parameter n)) =
      some (.normal (.object 6),original (.parameter n) n) := ⟨rfl,rfl⟩

theorem overrides (strict) :
    create (realm .replacement) (body strict .replacement) = some (.normal (.object 7),alternate) ∧
    readAt alternate 6 "prop" = some (num 5) ∧ readAt alternate 7 "prop" = some .undef ∧
    readAt alternate 7 "feat" = some (num 6) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  let f := captured strict .replacement
  apply FunctionReturn.finish (result := .object 7)
  apply ReturnFlow.returns
  exact repack (show f.get "arg" = some (num 5) from rfl)
    (repack (show putAt (initial (realm .replacement)) 6 "prop" (num 5) =
      some (original .replacement 5) from rfl)
      (repack (show f.get "arg" = some (num 5) from rfl)
        (repack five (repack (show (f.assign "arg" (num 6)).get "arg" = some (num 6) from rfl) rfl))))

def absent (h : World) : Option V := do
  guard ((h.extra.globals.own (key "__func")).isNone)
  pure (str "undefined")

def run (strict : Bool) (k : Kind) : Option (List V) := do
  let a ← absent (realm k)
  let (.normal (.object i),h) ← create (realm k) (body strict k) | none
  let x ← readAt h i "prop"
  let b ← absent h
  match k with
  | .replacement => pure [a,x,← readAt h i "feat",b]
  | _ => pure [a,x,b]

def results : Kind → List V
  | .constant n | .parameter n => [str "undefined",num n,str "undefined"]
  | .replacement => [str "undefined",.undef,num 6,str "undefined"]

theorem outputs (strict k) : run strict k = some (results k) := by
  cases k with
  | constant _ | parameter _ => rfl
  | replacement =>
    exact repack (show absent (realm .replacement) = some (str "undefined") from rfl)
      (repack (overrides strict).1 rfl)

end PrivateName

end JsProof.Test262.FunctionAlias
