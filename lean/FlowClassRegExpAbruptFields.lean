import FlowClassStringCastStep
import FlowClassRegExpRow
import FlowClassRegExpAllocate
import FlowLinearIsolate
import Test262RegExpThrow

/-! Create the conversion hook object once per expression. The
    local registry is captured by the continuation; the object and its
    properties are allocated in the same heap as the regular expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpThrow.AbruptFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpCursor (Context Method)
open RegExpMatch.AccessFlow (checked check_effect assign assigned assign_effect)
open StringCast (Fields Registry Initialized)
open StringCast.CastFlow (initialized_iff loadPlan loadPlan_iff models conversion)
open Values (Text)
variable {c : Context} {m : Method} {x : StringCast.Frame} {h t : World}
  {e v : V} {s : Text} {fs : Fields}

def usingFields (fs : Fields) (k : Registry → V → Code V) : Code V :=
  .read fun h =>
    (Flow.Linear.isolate ⟨h,[]⟩ (loadPlan (.object fs))).bind fun arg =>
      .write arg.2.heap (k arg.2.methods arg.1)

theorem using_iff {k} : Runs machine (usingFields fs k) h e t ↔
    ∃ v f, Initialized ⟨h,[]⟩ (.object fs) v f ∧ Runs machine (k f.methods v) f.heap e t := by
  rw [usingFields,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,f⟩,_,make,rest⟩
    obtain ⟨built,rfl⟩ := Flow.Linear.isolate_iff.mp make
    exact ⟨v,f,loadPlan_iff.mp built,Runs.write_iff.mp rest⟩
  rintro ⟨v,f,init,run⟩
  exact ⟨(v,f),_,Flow.Linear.isolate_iff.mpr ⟨loadPlan_iff.mpr init,rfl⟩,.write run⟩

def reason {A : Type} : Objects.Completion A → Code V
  | .throwValue e => .done e
  | _ => .blocked "expected a thrown conversion value"

theorem reason_iff {A : Type} {op : Code (Objects.Completion A)} :
    Runs machine (op.bind reason) h e t ↔ Runs machine op h (.throwValue e) t := by
  constructor
  · intro ran
    obtain ⟨out,_,first,done⟩ := Runs.bind_iff.mp ran
    cases out <;> cases done
    exact first
  exact fun ran => .bind ran .done

theorem suppresses {A B : Type} {op : Code (Objects.Completion A)}
    (bad : Runs machine (op.bind reason) h e t) (k : A → Code (Objects.Completion B)) :
    Runs machine (Flow.ObjectEffect.next op k) h (.throwValue e) t :=
  .bind (reason_iff.mp bad) .done

end JsProof.Test262.RegExpThrow.AbruptFlow
