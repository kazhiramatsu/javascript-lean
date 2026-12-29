import Test262HTMLDDAGetMethod
import Test262WritePattern

/-! Bind the host object to the object-reference component of the
shared destructuring model. The supported grammar observes identity
and default selection only. No conversion or direct call on the
branded value is used while evaluating these patterns. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDADefaults
open Destructuring

def branded := Destructuring.Value.obj HTMLDDAGetMethod.slot

def project : Destructuring.Value → Objects.Value
  | .undef => .undef
  | .null => .primitive .null
  | .flag b => .primitive (.flag b)
  | .num n => .primitive (.number (.ofNat n))
  | .str s => .primitive (.text s)
  | .obj i => .object i
  | .symbol i => .symbol i

theorem host_read : Objects.Get HTMLDDAGetMethod.getter HTMLDDAGetMethod.initial
    HTMLDDAGetMethod.hostId (GeneratorMeta.key "IsHTMLDDA") (.object HTMLDDAGetMethod.hostId)
    1 (.normal (project branded),HTMLDDAGetMethod.initial) := HTMLDDAGetMethod.published

theorem selected (p : Destructuring.Pattern) (e : Destructuring.Expr) :
    Objects.HTMLDDA.truth HTMLDDAGetMethod.slot (project branded) = false ∧
    choose p e branded = pure branded ∧
    choose p e .undef = expression (targetName p) e :=
  ⟨rfl,present_no_default p e _ (by intro eq;cases eq),missing_chooses p e⟩

theorem retained (p : Destructuring.Pattern) (e : Destructuring.Expr) (s : State) (fuel : Nat) :
    (bindPattern (fuel+1) (.fallback p e) branded).run s = (bindPattern fuel p branded).run s :=
  fallback_preserves p e _ (by intro eq;cases eq) _ _

structure Names where
  subject : String
  counter : String
  count : String
  deriving Repr, Lean.ToExpr

inductive Header where
  | varArray | varObject | lexical | functions
  deriving Repr, Lean.ToExpr

inductive Site where
  | assign (name : String) (field : Option String) (array : Bool)
  | lexical (name : String) (array : Bool)
  | parameter (name : String) (before : Option (String × Nat))
  deriving Repr, Lean.ToExpr

structure Trial where
  site : Site
  supplied : Bool
  expected : Bool
  count : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  header : Header
  names : Names
  trials : List Trial
  deriving Repr, Lean.ToExpr

def Names.all (n : Names) := [n.subject,n.counter,n.count]
def Names.value (n : Names) (supplied : Bool) : Destructuring.Atom :=
  if supplied then .read n.subject else .const .undef

def Names.declarations (n : Names) (kind : Header) : List Setup :=
  let lexical := match kind with | .lexical | .functions => true | _ => false
  let subject := Setup.declare n.subject lexical (.atom (.const branded))
  let zero := Setup.declare n.count lexical (.atom (.const (.num 0)))
  let bump := Setup.routine n.counter ⟨false,[.bump n.count]⟩
  match kind with
  | .varArray => [subject,zero,bump]
  | _ => [zero,bump,subject]

def Program.initial (p : Program) : State :=
  let vars := p.trials.filterMap fun t => match t.site with
    | .assign x .. => some (x,Destructuring.Value.undef)
    | _ => none
  {globals := vars,heap := [(HTMLDDAGetMethod.slot,.object [])],nextId := 1}

def rhs (n : Names) (x : String) (array supplied : Bool) : Destructuring.Expr :=
  let v := Destructuring.Expr.atom (n.value supplied)
  if array then .array [v] else .object [(.name x,v)]

def target (n : Names) (x : String) (k : Option String) (array : Bool) : Destructuring.Pattern :=
  let place := match k with
    | none => Destructuring.Pattern.bind x
    | some name => .member (.atom (.read x)) (.key (.name name))
  let defaulted := Destructuring.Pattern.fallback place (.invoke n.counter)
  if array then .array [defaulted] else .object [.property (.key (.name x)) defaulted]

def assignValue (strict : Bool) (n : Names) (x : String) (k : Option String)
    (array supplied : Bool) : Action Destructuring.Value := do
  if k.isSome then install x false (.object [])
  let _ ← Write.assign strict (target n x k array) (rhs n x array supplied)
  let base ← readName x
  match k with
  | none => return base
  | some name => property base (.name name)

def lexicalValue (n : Names) (x : String) (array supplied : Bool) : Action Destructuring.Value := do
  changeState (fun s => {s with locals := [(x,none)]})
  let v ← expression "" (rhs n x array supplied)
  bindValue (target n x none array) v
  readName x

def parameterValue (n : Names) (x : String) (before : Option (String × Nat))
    (supplied : Bool) : Action Destructuring.Value := do
  let actual ← atom (n.value supplied)
  let locals := match before with
    | none => [(x,none)]
    | some (name,_) => [(name,none),(x,none)]
  changeState (fun s => {s with locals})
  if let some (name,k) := before then bindValue (.bind name) (.num k)
  bindValue (.fallback (.bind x) (.invoke n.counter)) actual
  let result ← readName x
  leaveScope
  return result

def Trial.evaluate (t : Trial) (strict : Bool) (n : Names) : Action Destructuring.Value :=
  match t.site with
  | .assign x k array => assignValue strict n x k array t.supplied
  | .lexical x array => lexicalValue n x array t.supplied
  | .parameter x b => parameterValue n x b t.supplied

end JsProof.Test262.HTMLDDADefaults
