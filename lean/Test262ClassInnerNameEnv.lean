import Test262TargetSuperClass
import Test262ClassBindingsEnvironment

/-!
The class name is a strict immutable binding in a captured declarative environment. The outer declaration binding can change independently. A class expression introduces no outer C.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassInnerName
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

inductive Form where
  | declaration | expression
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Site where
  | ctor | method | getter | setter
  deriving Lean.ToExpr, Repr, DecidableEq

def sites := [Site.ctor,.method,.getter,.setter]

def Site.slot : Site → String
  | .ctor => "Cc"
  | .method => "Cm"
  | .getter => "Cgx"
  | .setter => "Csx"

def Form.outer : Form → String
  | .declaration => "C"
  | .expression => "Cv"

def Form.slot (f : Form) (s : Site) :=
  match f with
  | .declaration => "C2"
  | .expression => s.slot

def context (f : Form) : ClassBindings.State := {globals := [(f.outer,.constructor)]}

def env (f : Form) := ((context f).fresh (some "C")).initialize

def reader : ClassBindings.Closure := ⟨.inside,.read "C"⟩
def writer (v : Datum) : ClassBindings.Closure := ⟨.inside,.write "C" v⟩

def privateName (f : Form) (v : Datum) :=
  reader.invoke (env f) = some (.value .constructor,env f) ∧
  (writer v).invoke (env f) = some (.typeError,env f)

theorem immutable (f : Form) (v : Datum) : privateName f v :=
  ClassBindings.immutable (s:=env f) (x:="C") rfl rfl v

theorem deferred (f : Form) (v : Datum) :
    let pending := (context f).fresh (some "C")
    pending.get .inside "C" = some .referenceError ∧
    pending.set .inside "C" (.scalar v) = some (.referenceError,pending) :=
  ClassBindings.temporal_dead_zone (context f) "C" _

theorem outside (v : Datum) :
    let s := env .declaration
    let t := s.put "C" (.scalar v)
    s.set .outside "C" (.scalar v) = some (.value (.scalar .undef),t) ∧
    s.get .inside "C" = some (.value .constructor) ∧
    t.get .outside "C" = some (.value (.scalar v)) ∧
    reader.invoke t = some (.value .constructor,t) ∧
    (writer v).invoke t = some (.typeError,t) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem no_outer_C :
    (env .expression).outside "C" = none ∧
    (env .expression).outside "Cv" = some .constructor := ⟨rfl,rfl⟩

def reference := Objects.Value.object 7

def captured (f : Form) : Option V :=
  match reader.invoke (env f) with
  | some (.value .constructor,_) => some reference
  | _ => none

theorem captured_value (f : Form) : captured f = some reference := rfl

def clear := root.put (key "C2") (varProperty .undef)
def add (o : Object) (s : String) := o.put (key s) (varProperty .undef)
def cc := add root "Cc"
def cm := add cc "Cm"
def cg := add cm "Cgx"
def cs := add cg "Csx"
def cv := add cs "Cv"
def expression := cv.put (key "Cv") (varProperty reference)

def Declared (strict : Bool) : Form → Prop
  | .declaration =>
    GlobalVar.Introduced global strict initial (key "C2") (initial.setNode global clear) ∧
    ∃ e, TargetSuper.lexically strict clear [("C",7)] = some e ∧
      e.read (.script strict) (key "C") = some reference ∧
      e.target.own (key "C") = none
  | .expression =>
    GlobalVar.Introduced global strict initial (key "Cc") (initial.setNode global cc) ∧
    GlobalVar.Introduced global strict (initial.setNode global cc) (key "Cm")
      (initial.setNode global cm) ∧
    GlobalVar.Introduced global strict (initial.setNode global cm) (key "Cgx")
      (initial.setNode global cg) ∧
    GlobalVar.Introduced global strict (initial.setNode global cg) (key "Csx")
      (initial.setNode global cs) ∧
    GlobalVar.Introduced global strict (initial.setNode global cs) (key "Cv")
      (initial.setNode global cv)

theorem declared (strict : Bool) (f : Form) : Declared strict f := by
  cases f with
  | declaration => exact ⟨GlobalVar.introduced rfl _,_,rfl,rfl,rfl⟩
  | expression => exact ⟨GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,
      GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,GlobalVar.introduced rfl _⟩

end JsProof.Test262.ClassInnerName
