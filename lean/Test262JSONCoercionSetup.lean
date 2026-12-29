import Test262OwnCheckCall
import Test262JSONDirect

/-! A fresh receiver for each closed JSON.parse call. Methods and
getters are allocated by the ordinary object-literal builder.
Their effects are local to this call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONCoercion
open Values Objects
open Objects.Assign (bind_some_iff)
open OwnCheck (State Element Context)
open GeneratorMeta (V)

def receiver := OwnCheck.initial.nodes.length

def fresh := (OwnCheck.initial.allocate {prototype := some OwnCheck.objectProto}).2

def setup (fields : List Element) := OwnCheck.build receiver fresh fields

inductive Installs : State → List Element → State → Prop where
  | done : Installs s [] s
  | step (one : x.install s receiver = some t) (rest : Installs t xs last) :
      Installs s (x::xs) last

theorem installed {fields h} (ok : setup fields = some h) : Installs fresh fields h := by
  unfold setup at ok
  generalize fresh = s at ok ⊢
  induction fields generalizing s with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    rw [OwnCheck.build] at ok
    obtain ⟨t,one,rest⟩ := bind_some_iff.mp ok
    exact .step one (ih t rest)

def convert (s : State) :=
  Conversion.Exotic.run OwnCheck.ops OwnCheck.toPrimitive s (some .string) (.object receiver)

def Converted (s : State) :=
  Conversion.Exotic.Converts OwnCheck.ops OwnCheck.toPrimitive s (some .string) (.object receiver)

theorem conversion {s out} : convert s = some out ↔ Converted s out :=
  Conversion.Exotic.run_iff

def explicitlyThrows : OwnCheck.Exit → Bool
  | .raises => true
  | .returns _ => false

def latest (s : State) : Bool :=
  match s.extra.log with
  | .callback _ id recv _ :: _ =>
    decide (recv = receiver) && (OwnCheck.fn s id).any fun body => explicitlyThrows body.exit
  | _ => false

def raised (s : State) (error : ObjectId) :=
  decide (error + 1 = s.nodes.length) && (s.node error).isSome && latest s

def HarnessError (s : State) (error : ObjectId) :=
  error + 1 = s.nodes.length ∧ (s.node error).isSome = true ∧
  ∃ getter id args log body, s.extra.log = .callback getter id receiver args :: log ∧
    OwnCheck.fn s id = some body ∧ body.exit = .raises

theorem harness_error {s error} (ok : raised s error = true) : HarnessError s error := by
  obtain ⟨newest,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨allocated,existsNode⟩ := Bool.and_eq_true_iff.mp newest
  refine ⟨of_decide_eq_true allocated,existsNode,?_⟩
  unfold latest at last
  cases log : s.extra.log with
  | nil => rw [log] at last; cases last
  | cons event events =>
    rw [log] at last
    cases event with
    | truth | same | caught => cases last
    | callback getter id recv args =>
      obtain ⟨target,fn⟩ := Bool.and_eq_true_iff.mp last
      have this := of_decide_eq_true target
      subst recv
      cases found : OwnCheck.fn s id with
      | none => rw [found] at fn; cases fn
      | some body =>
        rw [found] at fn
        refine ⟨getter,id,args,events,body,rfl,found,?_⟩
        change explicitlyThrows body.exit = true at fn
        cases why : body.exit with
        | returns => rw [why] at fn; cases fn
        | raises => rfl

end JsProof.Test262.JSONCoercion
