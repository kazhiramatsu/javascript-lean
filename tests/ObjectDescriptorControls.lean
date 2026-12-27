import ObjectDefineProperties
import Test262Reflexivity

/-! Concrete boundaries for ordinary descriptor semantics. The call
log records getter order, original receiver and arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace JsProof.Objects.Properties.Controls

private def a : Key := .string [97]
private def b : Key := .string [98]
private def yes : Value := .primitive (.flag true)
private def no : Value := .primitive (.flag false)
private def frozen (x : Value) : Descriptor := .data x false false false
private def fixed (x : Value) := ({} : Object).put a (frozen x)
private def locked (x : Value) := ({} : Object).put a (.data x true true false)
private def field (o : Object) (f : Field) (x : Value) := o.put f.key (.fresh x)
private def watch (o : Object) (f : Field) (id : Nat) :=
  o.put f.key (.accessor (some id) none true true)

theorem absent_defaults : define {} a {} = some (fixed .undef) := by kernel_rfl

theorem closed_creation : define { extensible := false } a {} = none := by kernel_rfl

theorem closed_redefinition : define { locked yes with extensible := false } a { value := some no } =
    some { locked no with extensible := false } := by kernel_rfl

theorem cannot_hide : define (locked yes) a { enumerable := some false } = none := by kernel_rfl

theorem cannot_replace_accessor :
    define (({} : Object).put a (.accessor (some 1) none true false))
      a { getter := some none } = none := by kernel_rfl

theorem cannot_convert_fixed : define (locked yes) a { setter := some none } = none := by kernel_rfl

theorem configurable_data_switch :
    define (({} : Object).put a (.fresh yes)) a { getter := some none } =
      some (({} : Object).put a (.accessor none none true true)) := by kernel_rfl

theorem configurable_accessor_switch :
    define (({} : Object).put a (.accessor (some 1) (some 2) true true))
      a { writable := some false } = some (({} : Object).put a (.data .undef false true true)) :=
  by kernel_rfl

theorem absent_setter_preserved :
    define (({} : Object).put a (.accessor (some 1) (some 2) false true))
      a { getter := some none } = some (({} : Object).put a (.accessor none (some 2) false true)) :=
  by kernel_rfl

theorem signed_zeros_differ :
    define (fixed (.primitive (.number .posZero))) a { value := some (.primitive (.number .negZero)) } =
      none := by kernel_rfl

theorem nan_same :
    define (fixed (.primitive (.number .nan))) a { value := some (.primitive (.number .nan)) } =
      some (fixed (.primitive (.number .nan))) := by kernel_rfl

theorem freezing_allowed : define (locked no) a { value := some yes, writable := some false } =
    some (({} : Object).put a (.data yes false true false)) := by kernel_rfl

theorem proxy_cannot_pretend_to_freeze :
    Proxies.compatible (.data no true true false) (.data yes false true false) = false := by kernel_rfl

private abbrev Log := List (ObjectId × Value × List Value)
private def initial (nodes : List Object) : Heap Log := ⟨nodes,[]⟩
private def logged (id : ObjectId) (recv : Value) (args : List Value) (h : Heap Log) : Heap Log :=
  { h with extra := h.extra ++ [(id,recv,args)] }

private def hooks : Hooks Log where
  callable := fun _ i => i ≥ 2
  call := fun id recv args h =>
    let t := logged id recv args h
    match id with
    | 2 => (.normal yes,t)
    | 3 => (.normal .undef,t)
    | 4 => (.throwValue no,t)
    | 5 => (.normal (.object 2),t)
    | 6 => (.normal yes,t.setNode 0 { extensible := false })
    | 7 => (.normal (.object 2),t.setNode 1 (({} : Object).put (.symbol 4) (.fresh no)))
    | _ => (.typeError,t)

private def tagged (h : Heap Log) (i : ObjectId) (who := 1) : Heap Log :=
  logged i (.object who) [] h

private def inherited : Heap Log :=
  initial [{}, { prototype := some 2 }, watch {} .value 2]

theorem inherited_read :
    toDescriptor hooks inherited 2 (.object 1) =
      some (.normal { value := some yes },tagged inherited 2) := by kernel_rfl

theorem unresolved_prototype :
    toDescriptor hooks inherited 1 (.object 1) = none := by kernel_rfl

private def altered : Heap Log := initial [{},watch {} .value 6]

theorem conversion_before_target_read :
    defineProperty .object hooks altered 1 (.object 0) a (.object 1) =
      some (.typeError,(tagged altered 6).setNode 0 { extensible := false }) := by kernel_rfl

theorem reflect_reports_false :
    defineProperty .reflect hooks altered 1 (.object 0) a (.object 1) =
      some (.normal no,(tagged altered 6).setNode 0 { extensible := false }) := by kernel_rfl

theorem primitive_target_skips_conversion :
    defineProperty .object hooks altered 1 .undef a (.object 1) =
      some (.typeError,altered) := by kernel_rfl

private def conflict : Heap Log :=
  initial [{}, watch (watch (field {} .value yes) .getter 3) .setter 4]

theorem mixed_checked_after_reads :
    defineProperty .reflect hooks conflict 1 (.object 0) a (.object 1) =
      some (.throwValue no,tagged (tagged conflict 3) 4) := by kernel_rfl

private def early : Heap Log := initial [{},watch (watch {} .getter 2) .setter 4]

theorem noncallable_preempts_setter :
    toDescriptor hooks early 1 (.object 1) = some (.typeError,tagged early 2) := by kernel_rfl

private def allFields : Heap Log :=
  let h := watch (watch (watch {} .configurable 2) .writable 3) .value 2
  initial [{},watch (watch (watch h .getter 3) .setter 3) .enumerable 2]

theorem mixed_reads_in_spec_order :
    toDescriptor hooks allFields 1 (.object 1) =
      some (.typeError,{ allFields with extra :=
        ([2,2,2,3,3,3].map fun i => (i,.object 1,[])) }) := by kernel_rfl

private def firstSecond (o : Object) (d : Descriptor) :=
  (o.put a (.fresh (.object 2))).put b d

private def failConvert : Heap Log :=
  initial [{},firstSecond {} (.accessor (some 4) none true true),field {} .value yes]

theorem conversion_failure_before_effect :
    defineProperties hooks failConvert 1 0 1 = some (.throwValue no,tagged failConvert 4) := by kernel_rfl

private def denySecond : Heap Log :=
  initial [({} : Object).put b (frozen no),firstSecond {} (.fresh (.object 2)),field {} .value yes]

theorem write_failure_after_effect :
    defineProperties hooks denySecond 1 0 1 =
      some (.typeError,denySecond.setNode 0 ((({} : Object).put b (frozen no)).put a (frozen yes))) :=
  by kernel_rfl

private def mutateKeys : Heap Log :=
  let getter := ({} : Object).put a (.accessor (some 7) none true true)
  initial [{},getter.put b (.accessor (some 4) none true true),field {} .value yes]

theorem deleted_ignored_addition_not_revisited :
    defineProperties hooks mutateKeys 1 0 1 = some (.normal (.object 0),
      ((tagged mutateKeys 7).setNode 1 (({} : Object).put (.symbol 4) (.fresh no))).setNode 0 (fixed yes)) :=
  by kernel_rfl

private def hidden : Heap Log :=
  initial [{},firstSecond {} (.accessor (some 4) none false true),field {} .value yes]

theorem hidden_getter_skipped :
    defineProperties hooks hidden 1 0 1 = some (.normal (.object 0),hidden.setNode 0 (fixed yes)) :=
  by kernel_rfl

#print axioms JsProof.Objects.Properties.Controls.absent_defaults
#print axioms JsProof.Objects.Properties.Controls.closed_creation
#print axioms JsProof.Objects.Properties.Controls.closed_redefinition
#print axioms JsProof.Objects.Properties.Controls.cannot_hide
#print axioms JsProof.Objects.Properties.Controls.cannot_replace_accessor
#print axioms JsProof.Objects.Properties.Controls.cannot_convert_fixed
#print axioms JsProof.Objects.Properties.Controls.configurable_data_switch
#print axioms JsProof.Objects.Properties.Controls.configurable_accessor_switch
#print axioms JsProof.Objects.Properties.Controls.absent_setter_preserved
#print axioms JsProof.Objects.Properties.Controls.signed_zeros_differ
#print axioms JsProof.Objects.Properties.Controls.nan_same
#print axioms JsProof.Objects.Properties.Controls.freezing_allowed
#print axioms JsProof.Objects.Properties.Controls.proxy_cannot_pretend_to_freeze
#print axioms JsProof.Objects.Properties.Controls.inherited_read
#print axioms JsProof.Objects.Properties.Controls.unresolved_prototype
#print axioms JsProof.Objects.Properties.Controls.conversion_before_target_read
#print axioms JsProof.Objects.Properties.Controls.reflect_reports_false
#print axioms JsProof.Objects.Properties.Controls.primitive_target_skips_conversion
#print axioms JsProof.Objects.Properties.Controls.mixed_checked_after_reads
#print axioms JsProof.Objects.Properties.Controls.noncallable_preempts_setter
#print axioms JsProof.Objects.Properties.Controls.mixed_reads_in_spec_order
#print axioms JsProof.Objects.Properties.Controls.conversion_failure_before_effect
#print axioms JsProof.Objects.Properties.Controls.write_failure_after_effect
#print axioms JsProof.Objects.Properties.Controls.deleted_ignored_addition_not_revisited
#print axioms JsProof.Objects.Properties.Controls.hidden_getter_skipped

end JsProof.Objects.Properties.Controls
