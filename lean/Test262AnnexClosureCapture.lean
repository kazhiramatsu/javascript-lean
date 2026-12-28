import Test262AnnexBinding
import Test262ReturnFlowCall

/-!
A fresh ordinary block function closes over its mutable lexical f. Annex B copies the function object to a separate variable cell. A procedure also saves that object in the Script varBinding property before discarding its caller frame. An eval at global level retains f directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexClosure
open Values (Text)
open AnnexEval (V State Home Form Route bindings executeBlock get enter)
open AnnexBinding (initialized published into_binding)
open AnnexConflict (restore)
open GeneratorMeta (key num str repack)

structure Code where
  form : Form
  n : Nat
  returned : Text
  deriving Lean.ToExpr

structure Closure where
  route : Route
  code : Code
  deriving Lean.ToExpr

def Closure.home (p : Closure) := p.route.home

def Closure.initial (p : Closure) := initialized p.home p.code.form
def Closure.self (p : Closure) := (enter p.initial (.text p.code.returned)).localF
def Closure.realm (p : Closure) := published p.home p.initial (.text p.code.returned)
def Closure.output (p : Closure) : V := .primitive (.text p.code.returned)
def Closure.assigned (p : Closure) := num p.code.n

def create (p : Closure) : Option State := do
  let s ← bindings .absent p.home true p.code.form.declarations {}
  executeBlock p.home ⟨p.code.form,.text p.code.returned⟩ s

theorem declarationPass (home : Home) (form : Form) :
    bindings .absent home true form.declarations {} = some (initialized home form) := by
  cases home <;> cases form <;> rfl

theorem created (p : Closure) : create p = some p.realm :=
  repack (declarationPass ..) ((AnnexEval.executeBlock_iff
    (b := ⟨p.code.form,.text p.code.returned⟩)).mpr
    ⟨AnnexEval.selects _,into_binding ..⟩)

theorem published_self (p : Closure) : get p.realm p.home .f = some p.self :=
  (into_binding p.home p.code.form (.text p.code.returned)).target

/-- The ordinary function's return literal is one component of the
implementation. Every actual invocation also performs its three writes. -/
theorem returnLiteral (p : Closure) : AnnexEval.invoke p.realm p.self = some p.output :=
  (into_binding p.home p.code.form (.text p.code.returned)).call

def globalAlias (p : Closure) : Objects.Object :=
  match p.home with
  | .caller => {properties := [(key "varBinding",.data .undef true true false)]}
  | .global => {}

def capture (p : Closure) (s : State) : Option Objects.Object :=
  match p.home with
  | .caller => do
    let v ← get s .caller .f
    AnnexEval.overwrite (globalAlias p) "varBinding" v
  | .global => some {}

def preserved (p : Closure) : Objects.Object :=
  match p.home with
  | .caller => {properties := [(key "varBinding",.data p.self true true false)]}
  | .global => {}

theorem captured (p : Closure) : capture p p.realm = some (preserved p) := by
  have ok := published_self p
  unfold capture preserved globalAlias
  cases h : p.home with
  | caller =>
    rw [h] at ok
    exact repack ok rfl
  | global => rfl

def recovered (p : Closure) := restore p.home p.realm

def permanent (p : Closure) : Option V :=
  match p.home with
  | .caller => AnnexEval.own (preserved p) "varBinding"
  | .global => get (recovered p) .global .f

theorem alias (p : Closure) : permanent p = some p.self := by
  unfold permanent preserved recovered
  have v := published_self p
  cases e : p.home with
  | caller => rfl
  | global =>
    rw [e] at v
    exact v

theorem survives (p : Closure) :
    AnnexEval.invoke (recovered p) p.self = some p.output := by
  unfold recovered
  cases p.home <;> exact returnLiteral p

theorem different (p : Closure) : p.self ≠ p.assigned := by
  intro eq
  cases eq

end JsProof.Test262.AnnexClosure
