import Test262RegExpTraceAccess
import ObjectRegExpRender
import ObjectRegExpReplace

/-! A rest-parameter function receives the ordered argument list and
constructs an own-element array. Each observation of its length or a
formal index is made by [[Get]], independently of the asserted
argument list. The ordinary return value is the body literal. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpReplaceTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace

inductive Replacer where
  | literal (template : Text)
  | function (returns : Text)
  deriving Lean.ToExpr, Repr

abbrev fn := 5

def Replacer.value : Replacer → Objects.Value
  | .literal template => str template
  | .function _ => .object fn

def rest (h : World) (args : List Objects.Value) : Option (ObjectId × World) := do
  let a ← Arrays.literal (some arrayProto) (args.map some)
  return h.allocate a

def observedKeys := lengthKey :: (List.range 5).map indexKey

def observedArgs (t : World) (i : ObjectId) : List Key → Option (List Objects.Value)
  | [] => some []
  | k::ks => do
    let (.normal v,_) ← Objects.get getter t i k (.object i) 4 | none
    return v :: (← observedArgs t i ks)

def body (returns : Text) (args : List Objects.Value) (h : World) :
    Option (Outcome State Objects.Value) := do
  let (i,t) ← rest h args
  let seen ← observedArgs t i observedKeys
  return (.normal (str returns),note (.callback seen) t)

theorem body_exact {returns : Text} {h u : World} {args : List Objects.Value}
    {v : Objects.Value} (ok : body returns args h = some (.normal v,u)) :
    ∃ i t a seen, Arrays.literal (some arrayProto) (args.map some) = some a ∧
      h.allocate a = (i,t) ∧ observedArgs t i observedKeys = some seen ∧
      v = str returns ∧ u = note (.callback seen) t := by
  obtain ⟨⟨i,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,built,allocated⟩ := Assign.bind_some_iff.mp ready
  obtain ⟨seen,read,ended⟩ := Assign.bind_some_iff.mp rest
  cases ended
  exact ⟨i,t,a,seen,built,Option.some.inj allocated,read,rfl,rfl⟩

def dispatch (r : Replacer) (h : World) (f self : Objects.Value) (args : List Objects.Value) :=
  match r,f,self with
  | .function returns,.object 5,.primitive .undef => body returns args h
  | _,_,_ => call h f self args

def callable (r : Replacer) : Objects.Value → Bool
  | .object 14 => true
  | .object 5 => match r with | .function _ => true | _ => false
  | _ => false

def matcher (r : Replacer) : RegExpExec.Ops State :=
  {exec with
    strings.conversion := {strings.conversion with
      callable := fun _ v => callable r v
      call := dispatch r}}

theorem exec_callback (r : Replacer) (h : World) (subject : Text) :
    (matcher r).strings.conversion.call h (.object 14) (.object original) [str subject] =
      some (nextResult h subject) := by cases r <;> rfl

theorem replace_callback (s : Text) (args : List Objects.Value) (h : World) :
    (matcher (.function s)).strings.conversion.call h (.object fn) .undef args =
      body s args h := rfl

end JsProof.Test262.RegExpReplaceTrace
