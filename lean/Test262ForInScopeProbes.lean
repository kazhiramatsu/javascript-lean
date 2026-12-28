import ObjectForInExact
import Test262ForOfScopeObserve
import Test262ForOfScopeProbeLaws
import Test262ForOfValuesText
import Test262ForOfArraySteps

/-!
ForIn/OfHeadEvaluation evaluates the computed source before
binding the iteration name. The property value is a retained closure
or a number, while the loop receives only the string key. Empty-string
destructuring executes a default even for the first binding. A closure
object in an ignored property value uses a projected function reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInScope
open JsProof.Values (Text)
open GeneratorMeta (ascii key str Store)
open ForOf.Lexical (Atom Site Place Probe Answer State Memory Closure collect globals temporary
  evaluate enter initializePattern statement shared lexical perform prepare)

inductive Form where
  | localX (outside : Atom) (whenCaptured : Place)
  | sharedX (before after : Atom) (direct : Bool)
  | bare (outside : Atom)
  deriving Lean.ToExpr

def text (x : Text) : Atom := .primitive (.text x)

def characters (x : Text) : List Atom := (ForOf.Sequence.pieces x).map text

def project : Atom → Atom
  | .object _ => .object 2
  | other => other

def single (name : Text) (v : Atom) : Store :=
  ⟨[{prototype := some 1,properties := [(.string name,.fresh (project v))]},{},{}],()⟩

def enumerate (h : Store) (n : Nat) :=
  (Objects.ForIn.run Objects.ForIn.still n h (Objects.ForIn.start 0)).map Prod.fst

def singleton (name : Text) (v : Atom) := enumerate (single name v) 4

theorem sole (name : Text) (v : Atom) : singleton name v = some [name] := by
  let h := single name v
  let ready : Objects.ForIn.Cursor := {base := some 0,seen := [name],todo := some []}
  have node : h.node 0 = some {prototype := some 1,properties := [(.string name,.fresh (project v))]} := rfl
  have desc : (({prototype := some 1,properties := [(.string name,.fresh (project v))]} : Objects.Object).own
      (.string name)) = some (.fresh (project v)) := by
    exact Objects.Object.own_put {prototype := some 1} (.string name) (.fresh (project v))
  have first : Objects.ForIn.Step h (Objects.ForIn.start 0) (.emit name ready) :=
    .visible rfl node rfl (fun mem => by cases mem) desc rfl
  change (Objects.ForIn.run Objects.ForIn.still 4 h (Objects.ForIn.start 0)).map Prod.fst = _
  rw [Objects.ForIn.run,first.run]
  rfl

def base (outside : Atom) (timing : ForOf.Lexical.Timing) :=
  prepare ⟨outside,timing,⟨true,0⟩,false,none,[]⟩

def source : Form → Text × Atom × State
  | .localX outside .absent => (ascii "i",ForOf.Lexical.num 0,base outside .absent)
  | .localX outside .insideArray =>
    let (v,s) := evaluate (temporary globals true) (base outside .beforeLet) (.capture .probeType)
    (ascii "i",v,s)
  | .localX outside .beforeArray =>
    let (v,s) := evaluate (temporary globals true) (base outside .absent) (.capture .probeType)
    (ascii "i",v,s)
  | .sharedX before after direct =>
    let env := temporary globals false
    let s := base before .beforeVar
    let t := if direct then (evaluate env s (.evalVar after)).2 else s
    let (v,u) := evaluate env t (.capture .returning)
    ([],v,u)
  | .bare outside =>
    let (v,s) := evaluate (temporary globals true) (base outside .afterLet) (.capture .probeType)
    (ascii "i",v,s)

def visit (s : State) (name : Text) : Form → State
  | .bare _ => (enter s true (text name)).2
  | .localX _ _ =>
    let (env,t) := initializePattern s ⟨true,1⟩ (characters name)
    statement env t .capture
  | .sharedX _ after direct =>
    let (env,t) := initializePattern s ⟨false,0⟩ (characters name)
    statement env t (if direct then .capture else .reassign after)

def run (p : Form) : Option State := do
  let (k,v,s) := source p
  let [name] ← singleton k v | none
  pure (visit s name p)

theorem ran (p : Form) : run p = some (visit (source p).2.2 (source p).1 p) := by
  rw [run]
  cases source p with
  | mk k pair =>
    cases pair
    dsimp only
    rw [sole]
    rfl

theorem shared_run (before after : Atom) (direct : Bool) :
    run (.sharedX before after direct) = some (perform (shared before after direct [])) := by
  rw [ran]
  cases direct <;> rfl

theorem local_run (outside : Atom) (place : Place) :
    run (.localX outside place) = some (perform (lexical outside (str "i") place [])) := by
  rw [ran]
  cases place <;> rfl

end JsProof.Test262.ForInScope
