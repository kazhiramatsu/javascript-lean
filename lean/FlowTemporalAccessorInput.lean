import FlowTemporalFieldsBag
import FlowTemporalPath
import Test262TemporalAccessor

/-!
Resolve constructor and factory references before converting the input.
Exact integer tests check the binary64 value itself. The conversion
equivalence therefore also covers exact literals above 2^53.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessorComposition
open Objects Objects.Temporal TemporalAccessor
open GeneratorMeta (V key)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)
open Projection (Scalar)
variable {S : Type} {w t u z : World S} {r : TemporalAccessor.Realm}
  {a : Row} {s : Site} {strict : Bool} {p : TemporalAccessor.Program}
  {sys : TemporalWorld.Machine S} {i : ObjectId} {v : Payload}
  {xs ys : List Row} {e f g : Env} {x : String} {k : Key} {global : Object}

open TemporalWorld
open TemporalConstruct (Input Literal)
open TemporalFields (exactInt integer_iff)

def resolve (strict : Bool) (r : TemporalAccessor.Realm) :
    TemporalAccessor.Source → Code S Unit
  | .construct p =>
    seq (path strict {} r.root r.ctor (.ctor p.family.name))
      (slot r.ctor (key "prototype") (.object (r.proto p.family)))
  | .fromISO family _ =>
    path strict {} r.root r.factory (.method family.name false "from")

theorem resolve_iff {src : TemporalAccessor.Source} :
    Flow.Runs sys (resolve strict r src) w () t ↔ Lookup strict r w src ∧ w = t := by
  cases src with
  | construct => rw [resolve,path_step,checked_iff,Lookup,and_assoc]
  | fromISO => rw [resolve,path_iff,Lookup]

def precise : Literal → Bool
  | .integer n => exactInt n
  | _ => true

theorem precise_iff {n : Literal} : precise n = true ↔ n.Exact := by
  cases n with
  | integer => exact integer_iff
  | _ => exact ⟨fun _ => trivial, fun _ => rfl⟩

theorem exact_args {args : List Literal} :
    args.all precise = true ↔ ∀ lit, lit ∈ args → lit.Exact := by
  induction args with
  | nil => exact ⟨fun _ _ bad => (by cases bad),fun _ => rfl⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true,precise_iff,ih]
    constructor
    · rintro ⟨hd,tl⟩ y mem
      cases mem with
      | head => exact hd
      | tail _ inXs => exact tl y inXs
    · exact fun all => ⟨all _ (.head _),fun _ h => all _ (.tail _ h)⟩

def construct (a : Input) : Option Payload :=
  if a.args.all precise then
    match TemporalConstruct.convert a.args a.family with
    | some v => if v.family = a.family ∧ v.valid = true then some v else none
    | none => none
  else none

theorem construct_iff {arg : Input} : construct arg = some v ↔ arg.Valid v := by
  unfold construct TemporalConstruct.Input.Valid
  by_cases exacts : arg.args.all precise = true
  · rw [and_iff_right (exact_args.mp exacts)]
    rw [ite_eq_left exacts]
    cases val : TemporalConstruct.convert arg.args arg.family with
    | none => simp
    | some y =>
      dsimp only
      by_cases ok : y.family = arg.family ∧ y.valid = true
      · rw [ite_eq_left ok]
        exact ⟨fun hit => by cases hit; exact ⟨rfl,ok⟩,fun ⟨hit,_⟩ => by cases hit; rfl⟩
      · rw [ite_eq_right ok]
        exact ⟨fun bad => (by cases bad),fun ⟨hit,h⟩ => by cases hit; exact False.elim (ok h)⟩
  · exact ⟨fun bad => (by rw [ite_eq_right exacts] at bad; cases bad),
      fun h => False.elim (exacts (exact_args.mpr h.1))⟩

def convert : TemporalAccessor.Source → Option Payload
  | .construct a => construct a
  | .fromISO f text => (TemporalAccessor.Source.fromISO f text).evaluate

theorem convert_iff {src : TemporalAccessor.Source} :
    convert src = some v ↔ Converted src v := by
  cases src with
  | construct a =>
    rw [convert,construct_iff]
    exact ⟨Converted.ctor,fun h => by cases h; assumption⟩
  | fromISO f text =>
    constructor
    · exact converted (x := .fromISO f text)
    · intro h
      cases h with
      | iso parsed => rw [convert,Source.evaluate,parsed.run]; rfl

end JsProof.Test262.TemporalAccessorComposition
