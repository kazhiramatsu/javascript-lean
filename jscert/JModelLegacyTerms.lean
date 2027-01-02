import JModelLegacyInputs

/-!
A SameValue assertion evaluates both sides in sequence. The exceptional
path checks the error after the method has logged its effects. An
unsupported response cannot pass as a caught exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Test262 Test262.LegacyAccessors
open GeneratorMeta (V)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
variable {Q R : Type} {sys : System World Q R}
  {h t : World} {r : Response} {v : V} {c : LegacyAccessors.Call}

variable {p : Parts LegacyAccessors.State Q R} {x y : Term} {test : Bool}

def term (p : Parts LegacyAccessors.State Q R) : Term → Task Q R V
  | .expr e => .action (fun s => evaluate s e) "unsupported accessor expression"
  | .invoke c => normal (invoke p c) .done

theorem value (m : Matches sys operations p) :
    Runs sys (term p x) h v t ↔ x.Normal h v t := by
  cases x with
  | expr e => rw [term,Runs.action_iff,Term.Normal]
  | invoke action =>
    rw [term,normal_iff,Term.Normal]
    constructor
    · rintro ⟨_,_,ok,done⟩
      cases done
      exact (invoked m).mp ok
    · exact fun ok => ⟨_,_,(invoked m).mpr ok,.done⟩

def note (ok : Bool) (event : Event) : Task Q R Unit :=
  if ok then .read fun u => .write (record u event) (.done ())
  else .blocked "failed accessor observation"

theorem noted {ok : Bool} {event : Event} :
    Runs sys (note ok event) h () t ↔ ok = true ∧ t = record h event := by
  cases ok with
  | true =>
    rw [note,ite_eq_left rfl,Runs.read_iff,Runs.write_iff,Runs.done_iff]
    exact and_congr ⟨fun _ => rfl,fun _ => rfl⟩ eq_comm
  | false =>
    constructor
    · intro bad
      cases bad
    · rintro ⟨bad,_⟩
      cases bad

def compare (p : Parts LegacyAccessors.State Q R) (x y : Term) : Task Q R Unit :=
  (term p x).bind fun a => (term p y).bind fun b => note (Properties.same a b) (.same a b)

theorem compared (m : Matches sys operations p) :
    Runs sys (compare p x y) h () t ↔ Phase h (.same x y) t := by
  rw [compare,Runs.bind_iff,Phase]
  constructor
  · rintro ⟨a,s,left,rest⟩
    obtain ⟨b,u,right,final⟩ := Runs.bind_iff.mp rest
    obtain ⟨same,eq⟩ := noted.mp final
    cases (Properties.same_iff a b).mp same
    exact ⟨_,_,_,(value m).mp left,(value m).mp right,eq⟩
  · rintro ⟨a,s,u,left,right,eq⟩
    exact ⟨a,s,(value m).mpr left,Runs.bind_iff.mpr
      ⟨a,u,(value m).mpr right,noted.mpr ⟨(Properties.same_iff _ _).mpr rfl,eq⟩⟩⟩

def trap (p : Parts LegacyAccessors.State Q R) (test : Bool) (c : LegacyAccessors.Call) :
    Task Q R Unit :=
  (invoke p c).bind fun r => .read fun u => note (matchesError test u r) (.caught test)

theorem caught (m : Matches sys operations p) :
    Runs sys (trap p test c) h () t ↔ Phase h (.throws test c) t := by
  rw [trap,Runs.bind_iff,Phase]
  constructor
  · rintro ⟨r,u,one,last⟩
    obtain ⟨ok,eq⟩ := noted.mp (Runs.read_iff.mp last)
    exact ⟨r,u,(invoked m).mp one,matches_iff.mp ok,eq⟩
  · rintro ⟨r,u,one,ok,eq⟩
    exact ⟨r,u,(invoked m).mpr one,.read (noted.mpr ⟨matches_iff.mpr ok,eq⟩)⟩

end JsProof.JSCert.Registered.Accessors
