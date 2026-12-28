import ObjectRegExpConstruct

/-! ECMA-262 (2025) §22.2.4.1 steps 1 and 4. IsRegExp can perform
arbitrary work. Resolve the internal source using the heap it returns,
before allocation and without reading the public source getter. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpConstructor
open Values (Text)
open Outcome (after Follows Then)
variable {S : Type} {ops : Ops S} {h t : Heap S}

abbrev Sources (S : Type) := Heap S → ObjectId → Option Text

def runOn (ops : Ops S) (sources : Sources S) (h : Heap S) (i : ObjectId) (f : Text) :=
  after (ops.strings.isRegExp h (.object i)) fun isRx t =>
    after (select {ops with original := sources t} i isRx t) (construct ops f)

def BuiltOn (ops : Ops S) (sources : Sources S) (h : Heap S) (i : ObjectId) (f : Text) :=
  Then (ops.strings.isRegExp h (.object i)) fun isRx t =>
    Follows (Selected {ops with original := sources t} i isRx t) (Constructed ops f)

theorem runOn_iff : runOn ops sources h i f = some out ↔ BuiltOn ops sources h i f out :=
  Outcome.then_iff fun _ _ => Outcome.after_iff (fun _ => select_iff) fun _ _ => construct_iff

theorem stationary (ops : Ops S) (h : Heap S) (i : ObjectId) (f : Text) :
    runOn ops (fun _ => ops.original) h i f = run ops h i f := rfl

theorem after_query {sources : Sources S}
    (read : ops.strings.isRegExp h (.object i) = some (.normal answer,t))
    (slot : sources t i = some pattern) (f : Text) :
    runOn ops sources h i f = construct ops f (.primitive (.text pattern)) t := by
  have chosen := select_iff.mpr (branded (ops := {ops with original := sources t}) slot answer t)
  rw [runOn,read]
  change after (select _ _ _ _) (construct ops f) = _
  rw [chosen]
  rfl

theorem post_source {sources : Sources S}
    (read : ops.strings.isRegExp h (.object i) = some (.normal answer,t))
    (slot : sources t i = some pattern) :
    BuiltOn ops sources h i f out ↔ Constructed ops f (.primitive (.text pattern)) t out := by
  rw [← runOn_iff,after_query read slot,construct_iff]

end JsProof.Objects.RegExpConstructor
