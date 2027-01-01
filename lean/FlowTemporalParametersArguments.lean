import FlowTemporalParametersUse
import FlowTemporalAccessorInput

/-!
Evaluate both argument lists from their bindings, untouched suffixes
and raw numeric values. Constructor conversion consumes the resulting
runtime values and retains a proof that they decode to the original
literals. This separates a raw negative zero from the integer it denotes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


open TemporalAccessorComposition (precise exact_args)

def arguments (g : Goal) (e : Env) (s : Seed) (terms : Terms) : Code S (List V) :=
  if terms.useSeed then (use g e s).bind fun values => .done (values ++ terms.rest.map Atom.raw)
  else .done (terms.rest.map Atom.raw)

theorem use_values (ok : Use g e w s vs) : vs = s.items.map Atom.raw := by
  cases ok <;> rfl

theorem arguments_iff :
    Runs sys (arguments g e s terms) w vs t ↔
      Evaluated g e w s terms ∧ vs = (terms.expand s).map Atom.raw ∧ w = t := by
  rw [arguments,Evaluated]
  by_cases yes : terms.useSeed = true
  · rw [ite_eq_left yes,ite_eq_left yes,inspected_step use_iff]
    constructor
    · rintro ⟨got,ok,done⟩
      cases done
      have same := mapped s.items terms.rest
      rw [Terms.expand,ite_eq_left yes,use_values ok]
      exact ⟨⟨_,ok,(by rw [use_values ok]; exact same)⟩,same.symm,rfl⟩
    · rintro ⟨⟨_,ok,same⟩,rfl,rfl⟩
      exact ⟨_,ok,same.symm ▸ Runs.done⟩
  · rw [ite_eq_right yes,ite_eq_right yes,Terms.expand,ite_eq_right yes]
    exact ⟨(fun h => by cases h; exact ⟨rfl,rfl,rfl⟩),fun ⟨_,rfl,rfl⟩ => .done⟩

def numbers (h : Helper) (s : Seed) (x : Row) (vs : List V) : Code S Payload :=
  seq (ensure ((constructor h s x).args.all precise)) <|
    (pick (convert vs)).bind fun args => pick (Input.evaluate ⟨h.family,args⟩)

theorem numbers_iff :
    Runs sys (numbers h s x ((x.args.expand s).map Atom.raw)) w v t ↔
    (constructor h s x).evaluate = some v ∧ w = t := by
  rw [numbers,test_step,exact_args,inspected_step pick_iff]
  constructor
  · rintro ⟨admitted,parsed,decoded,used⟩
    have eq := converted (xs:=x.args.expand s) admitted
    cases Option.some.inj (eq.symm.trans decoded)
    exact pick_iff.mp used
  · rintro ⟨done,rfl⟩
    have ok := (TemporalConstruct.valid done).1
    exact ⟨ok,_,converted (xs:=x.args.expand s) ok,pick_iff.mpr ⟨done,rfl⟩⟩

def input (g : Goal) (e : Env) (h : Helper) (s : Seed) (x : Row) : Code S Payload :=
  (arguments g e s x.args).bind (numbers h s x)

theorem input_iff : Runs sys (input g e h s x) w v t ↔
    Evaluated g e w s x.args ∧ (constructor h s x).evaluate = some v ∧ w = t := by
  rw [input,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,args,used⟩
    obtain ⟨evaluated,rfl,rfl⟩ := arguments_iff.mp args
    exact ⟨evaluated,numbers_iff.mp used⟩
  · rintro ⟨evaluated,done,eq⟩
    exact ⟨_,_,arguments_iff.mpr ⟨evaluated,rfl,rfl⟩,numbers_iff.mpr ⟨done,eq⟩⟩

end JsProof.Test262.TemporalParametersComposition
