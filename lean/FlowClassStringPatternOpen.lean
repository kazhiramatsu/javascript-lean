import FlowClassStringPatternPerform

/-! An unboxed String call and a constructor share the same text
    conversion. Only construction allocates a wrapper. Setup follows
    the Prepared relation, whose receiver need not be short ASCII. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPattern.PatternFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode get fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open RegExpProtocol (Instance)

def receiver (s : Text) : Subject → Code V
  | .literal => .done (.primitive (.text s))
  | .stringCall => (path [stringBinding]).bind fun _ =>
    (convert (.primitive (.text s))).bind fun t => .done (.primitive (.text t))
  | .boxed => (path constructor).bind fun _ =>
    (convert (.primitive (.text s))).bind fun t => basic (.boxed (.datum (.text t)))

theorem receiver_iff {s subject v t} :
    Runs machine (receiver s subject) initial v t ↔ Made s subject v t := by
  constructor
  · intro ran
    cases subject with
    | literal => cases ran; exact .literal
    | stringCall =>
      obtain ⟨_,_,resolved,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨found,rfl⟩ := (path_effect ..).run.mp resolved
      obtain ⟨_,_,read,done⟩ := Runs.bind_iff.mp rest
      cases done
      exact .called (resolves.mp found) (convert_iff.mp read)
    | boxed =>
      obtain ⟨_,_,resolved,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨found,rfl⟩ := (path_effect ..).run.mp resolved
      obtain ⟨_,_,read,made⟩ := Runs.bind_iff.mp rest
      rw [Flow.Linear.runs_iff,basic_effect] at made
      exact .constructed (resolves.mp found) (convert_iff.mp read) made
  intro made
  cases made with
  | literal => exact .done
  | called resolved read =>
    exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr resolved,rfl⟩)
      (.bind (convert_iff.mpr read) .done)
  | constructed resolved read made =>
    exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr resolved,rfl⟩)
      (.bind (convert_iff.mpr read) (Flow.Linear.runs_iff.mpr ((basic_effect ..).trans made)))

def localPattern : Option RegExpSyntax.Literal → Code (Option Instance)
  | none => .done none
  | some pat => (allocate pat).bind fun r => .done (some r)

theorem local_iff {h p prior t} :
    Runs machine (localPattern p) h prior t ↔ Opens h p prior t := by
  constructor
  · intro ran
    cases p with
    | none => cases ran; exact .none
    | some pat =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      cases done
      exact .some (allocate_iff.mp made)
  intro saved
  cases saved with
  | none => exact .done
  | some made => exact .bind (allocate_iff.mpr made) .done

def setup (p : Setup) : Code Frame :=
  (receiver p.text p.receiver).bind fun v =>
  (localPattern p.localRegExp).bind fun prior =>
    .done ⟨v,prior⟩

theorem setup_iff {p f t} :
    Runs machine (setup p) initial f t ↔ Prepared p f t := by
  rw [setup,Runs.bind_iff]
  constructor
  · rintro ⟨v,h,made,next⟩
    obtain ⟨_,_,opened,done⟩ := Runs.bind_iff.mp next
    cases done
    exact ⟨h,receiver_iff.mp made,local_iff.mp opened⟩
  rintro ⟨h,made,opened⟩
  exact ⟨f.value,h,receiver_iff.mpr made,.bind (local_iff.mpr opened) .done⟩

end JsProof.Test262.StringPattern.PatternFlow
