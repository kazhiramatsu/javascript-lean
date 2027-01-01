import FlowDescriptorsProbe

/-!
A TypeError and a thrown value are different continuations. A RangeError
check reads the error identity table of the post-state. The native callback
and arrow cases both receive the effective strictness of the enclosing code
combined with their own directive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}
variable {code : Computation} {required range negate : Bool} {left right : DescriptorScripts.Expr}

def expect (code : Computation) (v : V) : Code Unit :=
  normal code fun observed => require (Test262.Properties.same observed v)

theorem expect_iff : Runs sys (expect code x) h () t ↔ Runs sys code h (.normal x) t := by
  rw [expect,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨v,u,ran,observed⟩
    obtain ⟨same,rfl⟩ := Flow.ObjectEffect.require_iff.mp observed
    cases (Test262.Properties.same_iff _ _).mp same
    exact ran
  · intro ran
    exact ⟨_,_,ran,Flow.ObjectEffect.require_iff.mpr ⟨(Test262.Properties.same_iff _ _).mpr rfl,rfl⟩⟩

def comparison (negate : Bool) (left right : DescriptorScripts.Expr) : Code Unit :=
  normal (expr left) fun a => normal (expr right) fun b =>
    require (Test262.Properties.same a b != negate)

theorem comparison_iff : Runs sys (comparison negate left right) h () t ↔
    ∃ a mid b, eval h left = some (.normal a,mid) ∧ eval mid right = some (.normal b,t) ∧
      (if negate then a ≠ b else a = b) := by
  rw [comparison,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨_,_,last,observed⟩ := Flow.ObjectEffect.normal_iff.mp tail
    obtain ⟨same,rfl⟩ := Flow.ObjectEffect.require_iff.mp observed
    exact ⟨_,_,_,expr_iff.mp first,expr_iff.mp last,DescriptorScripts.compare_iff.mp same⟩
  · rintro ⟨_,_,_,first,last,same⟩
    exact ⟨_,_,expr_iff.mpr first,Flow.ObjectEffect.normal_iff.mpr
      ⟨_,_,expr_iff.mpr last,Flow.ObjectEffect.require_iff.mpr
        ⟨DescriptorScripts.compare_iff.mpr same,rfl⟩⟩⟩

def catchType (required : Bool) (body : Computation) : Code Unit :=
  observe body (catches required)

theorem catchType_iff :
    Runs sys (catchType required (action strict a)) h () t ↔ Protected strict required h a t := by
  rw [← protectedStep_iff]
  exact observation (action_matches strict a) (catches required)

def assertThrows (range : Bool) (body : Computation) : Code Unit :=
  body.bind fun result => match range,result with
    | false,.typeError => .done ()
    | true,.throwValue (.object i) => inspect fun t => t.extra.rangeErrors.contains i
    | _,_ => .blocked "missing or unexpected exception"

theorem type_iff :
    Runs sys (assertThrows false code) h () t ↔ Runs sys code h .typeError t := by
  rw [assertThrows,Runs.bind_iff]
  constructor
  · rintro ⟨tag,_,ran,done⟩
    cases tag <;> cases done
    exact ran
  · intro ran; exact ⟨_,_,ran,.done⟩

theorem range_iff :
    Runs sys (assertThrows true code) h () t ↔
    ∃ i, Runs sys code h (.throwValue (.object i)) t ∧ t.extra.rangeErrors.contains i = true := by
  rw [assertThrows,Runs.bind_iff]
  constructor
  · rintro ⟨tag,_,ran,done⟩
    cases tag with
    | throwValue v =>
      cases v with
      | object i =>
        obtain ⟨valid,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp done
        exact ⟨i,ran,valid⟩
      | _ => cases done
    | _ => cases done
  · rintro ⟨i,ran,valid⟩
    exact ⟨_,_,ran,Flow.ObjectEffect.inspect_iff.mpr ⟨valid,rfl⟩⟩

theorem missing_throws (unavailable : perform strict h a = none) :
    ¬ Runs sys (assertThrows range (action strict a)) h () t := by
  intro run
  obtain ⟨_,_,first,_⟩ := Runs.bind_iff.mp run
  exact missing unavailable first

end JsProof.Test262.Descriptors
