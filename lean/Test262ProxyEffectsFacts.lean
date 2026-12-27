import Test262ProxyEffectsKeys
import Test262ProxyEffectsChanges

/-!
The post-trap target, and not its initially missing property, determines
whether the handler can claim success for a non-writable definition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s : World} {k : Key}

def stillWritable : Fields := {writable := some true, configurable := some false}
def declaredFixed : Fields := {writable := some false, configurable := some false}

def installed (s : World) (k : Key) : World :=
  {s with target := s.target.put k (.data .undef true false false), count := s.count + 1}

theorem installed_own : (installed s k).target.own k = some (.data .undef true false false) :=
  Object.own_put _ _ _

theorem creates_writable (room : s.count < 9007199254740991)
    (missing : s.target.own k = none) (openTarget : s.target.extensible = true) :
    s.record (.define k stillWritable) = some (installed s k) := by
  rw [World.record]
  refine repack (room_check room) ?_
  have editOk : edit s.target (.define k stillWritable) = some (installed s k).target := by
    have updated : Properties.validate s.target.extensible (s.target.own k) stillWritable =
        some (.data .undef true false false) := by rw [missing,openTarget]; rfl
    rw [edit]
    refine repack (x := ()) rfl ?_
    rw [ProxyOrigin.editTarget,updated]
    rfl
  exact repack editOk rfl

theorem definition_rejected {fields : Fields}
    (h : s.plan.trap = ⟨.defineProperty,.defineCount stillWritable,.scalar (flag true)⟩)
    (room : s.count < 9007199254740991) (missing : s.target.own k = none)
    (openTarget : s.target.extensible = true) (fixed : fields.writable = some false) :
    Invokes s (.define k fields) (.typeError,installed s k) := by
  refine .after (v := .scalar (flag true)) (.trap ?_ ?_ ?_) ?_
  · rw [h]; rfl
  · rw [h]; exact creates_writable room missing openTarget
  · rw [h]; rfl
  · have bad := Integrity.Proxy.still_writable (installed_own (s := s) (k := k)) fixed
    rw [validate,scalar,bad]; rfl

theorem descriptor_rejected
    (h : s.plan.trap = ⟨.getOwnPropertyDescriptor,.defineCount stillWritable,.descriptor declaredFixed⟩)
    (room : s.count < 9007199254740991) (missing : s.target.own k = none)
    (openTarget : s.target.extensible = true) :
    Invokes s (.own k) (.typeError,installed s k) := by
  refine .after (v := .own (some declaredFixed.complete)) (.trap ?_ ?_ ?_) ?_
  · rw [h]; rfl
  · rw [h]; exact creates_writable room missing openTarget
  · rw [h]; rfl
  · have bad : Proxies.honorsOwn (installed s k).target k (some declaredFixed.complete) = false := by
      unfold Proxies.honorsOwn
      rw [installed_own]
      rfl
    rw [validate,report,bad]; rfl

theorem retained_count {op x} (reg : s.plan.register = .counter x)
    (failed : Invokes s op (.typeError,installed s k)) :
    Ran s [.observe (.invoke op) .typeError,.observe .tracked (.same (num (s.count+1)))]
      ([.typeError,.same (num (s.count+1))],installed s k) :=
  .more (.observe (.invocation failed) .typeError)
    (.more (.observe (track_now (s := installed s k) reg) .same) .done)

theorem false_reflect_delete (strict : Bool) : deletion strict true false = truth false := by
  cases strict <;> rfl

theorem false_strict_delete : deletion true false false = .typeError := rfl
theorem false_sloppy_delete : deletion false false false = truth false := rfl

theorem false_reflect_set (strict : Bool) (v : V) : assignment strict true false v = truth false :=
  rfl

theorem false_strict_set (v : V) : assignment true false false v = .typeError := rfl
theorem false_sloppy_set (v : V) : assignment false false false v = returned v := rfl

theorem same_observation {x y ev} (ok : Observed (returned x) (.same y) ev) : x = y := by
  cases ok
  rfl
end JsProof.Test262.ProxyEffects
