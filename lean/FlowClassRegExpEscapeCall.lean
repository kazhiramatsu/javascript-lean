import FlowClassConfirm
import ObjectRegExpEscapeInvoke

/-! RegExp.escape rejects non-string values without performing ToString.
    Only the first code point can trigger the leading alphanumeric rule.
    Each code point contributes its own UTF-16 fragment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternEscape
open Objects
open Values (Text)
open Linear (Code machine effect sequence insist)
open Objects.RegExpEscape (build escape emit invoke)
variable {W : Type}

def encode : Bool → List Nat → Code W Text
  | _, [] => .done []
  | first, u :: rest => .read fun _ =>
    let head := emit first u
    (encode false rest).bind fun tail => .done (head ++ tail)

theorem encoded (first points) (w : W) :
    effect (encode first points) w = some (build first points,w) := by
  induction points generalizing first with
  | nil => rfl
  | cons _ _ ih =>
    rw [encode,effect,sequence,ih]
    rfl

def escapeString (s : Text) : Code W (Objects.Completion Text) :=
  insist (Strings.allowed s) <|
    (encode true (RegExpUnicode.points (Strings.Iteration.split s))).bind fun t =>
      insist (decide (t.length ≤ 9007199254740991)) (.done (.normal t))

def call : Objects.Value → Code W (Objects.Completion Text)
  | .primitive (.text s) => escapeString s
  | _ => .done .typeError

theorem string_effect (s : Text) (w : W) :
    effect (escapeString s) w =
      if Strings.allowed s && decide ((escape s).length ≤ 9007199254740991)
      then some (.normal (escape s),w) else none := by
  rw [escapeString,insist]
  cases Strings.allowed s
  · rfl
  rw [ite_eq_left rfl,sequence,encoded]
  change effect (insist (decide ((escape s).length ≤ 9007199254740991))
    (.done (Objects.Completion.normal (escape s)))) w = _
  cases decide ((escape s).length ≤ 9007199254740991) <;> rfl

theorem invoke_iff {σ : Type} {r v out} {h t : Heap σ} :
    Runs machine (call v) h out t ↔ invoke h r v = some (out,t) := by
  rw [Linear.runs_iff]
  cases v with
  | primitive d =>
    cases d with
    | text => rw [call,string_effect,invoke]
    | _ => rfl
  | _ => rfl

theorem returned {s out} {w u : W} :
    Runs machine (escapeString s) w (.normal out) u ↔
      Objects.RegExpEscape.Returned s out ∧ u = w := by
  rw [Linear.runs_iff,string_effect]
  constructor
  · intro ok
    split at ok
    next yes =>
      cases ok
      rw [Bool.and_eq_true] at yes
      have valid := Strings.allowed_iff.mp yes.1
      have clean := Objects.RegExpEscape.well_formed valid.1
      exact ⟨⟨valid,Objects.RegExpEscape.escape_iff.mp rfl,
        ⟨clean.1,of_decide_eq_true yes.2⟩,clean.2⟩,rfl⟩
    next => cases ok
  rintro ⟨ok,rfl⟩
  obtain ⟨before,done,after,_⟩ := ok
  rw [Objects.RegExpEscape.escape_iff.mpr done,Strings.allowed_iff.mpr before,decide_eq_true after.2]
  rfl

theorem no_coercion {v} {w u : W} :
    Runs machine (call v) w .typeError u ↔ (∀ s, v ≠ .primitive (.text s)) ∧ u = w := by
  rw [Linear.runs_iff]
  cases v with
  | primitive d =>
    cases d
    case text s =>
      rw [call,string_effect]
      constructor
      · split <;> intro no <;> cases no
      · exact fun eq => (eq.1 s rfl).elim
    all_goals
      exact ⟨fun yes => by cases yes; exact ⟨fun _ bad => (nomatch bad),rfl⟩,
        fun ⟨_,eq⟩ => by cases eq; rfl⟩
  | _ =>
    exact ⟨fun yes => by cases yes; exact ⟨fun _ bad => (nomatch bad),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq; rfl⟩

end JsProof.Flow.PatternEscape
