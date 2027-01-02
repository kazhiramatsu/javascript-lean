import JModelForInNames
import Test262ForInHead

/-!
Acquisition evaluates the left operand of a comma expression before
the singleton. The written property must be read back by enumeration.
A null head produces stop rather than an empty list of emitted keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInHeadSource
open Test262 Test262.ForInHead
open ForOf.Lexical (num Atom Answer)
open GeneratorMeta (ascii)
open IsolatedRead

def literal (k : Values.Text) (v : Atom) : Job Enumeration :=
  (ForInNames.single k v).bind fun ks => .done (.keys ks)

def create : Job GeneratorMeta.Store :=
  demand (ForInOrder.write fresh (ascii "key") (num 1))

def subject : Subject → Job Enumeration
  | .literal k v => literal k v
  | .comma left k v => (Flow.Plan.done left : Job Atom).bind fun _ => literal k v
  | .created => create.bind fun h => (ForInNames.keys h 3).bind fun ks => .done (.keys ks)
  | .empty =>
    (ForInNames.keys ⟨[{prototype := some 1},{}],()⟩ 3).bind fun ks => .done (.keys ks)
  | .null => .done .stop

theorem literal_eq (k : Values.Text) (v : Atom) :
    extract (literal k v) = simple k v := by
  rw [literal,link,ForInNames.single_eq,simple,ForInScope.sole]; rfl

theorem source_eq (s : Subject) : extract (subject s) = acquire s := by
  cases s with
  | literal k v => exact literal_eq k v
  | comma x k v => exact literal_eq k v
  | created =>
    rw [subject,link,create,asked,acquire]
    refine ModuleLogic.transition rfl ?_
    intro h
    rw [link,ForInNames.enumerated]
    rfl
  | empty => rfl
  | null => rfl

def count (lhs : ForInHead.Target) (rhs : Subject) : Job (List Answer) :=
  (subject rhs).bind fun
  | .keys [k] => (demand (assign lhs k)).bind fun y => .done [y,.normal (num 1)]
  | _ => .blocked "expected a single key"

theorem count_eq (lhs : ForInHead.Target) (rhs : Subject) :
    extract (count lhs rhs) = counted lhs rhs := by
  rw [count,link,source_eq,counted]
  refine ModuleLogic.transition rfl ?_
  intro missed
  cases missed with
  | stop => rfl
  | keys ks =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      cases ks with
      | nil => exact demand_link (assign lhs k) (fun y => .done [y,.normal (num 1)])
      | cons => rfl

def capture : Job (List Answer) :=
  (subject .created).bind fun
  | .keys [k] => demand (ForOf.Lexical.destructured
      (ForOf.Lexical.atValue (ForInScope.characters k) 0))
  | _ => .blocked "failed pattern capture"

theorem capture_eq : extract capture = pattern := by
  rw [capture,link,source_eq,pattern,ForInHead.created]
  dsimp only [Bind.bind,Option.bind]
  exact asked _

end JsProof.JSCert.Registered.ForInHeadSource
