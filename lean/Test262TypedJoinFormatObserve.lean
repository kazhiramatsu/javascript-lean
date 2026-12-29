import Test262TypedJoinFormatMatch
import Test262TypedJoinFormatTrail
import Test262TypedJoinFormatOrder
import Test262TypedColumn

/-!
Map runs once per row before the expected join. The message
conversion, when present, follows the typed call. Every admitted
encoding, including every NaN payload, is handled by the same proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)
open ArrayJoin (item)
open TypedArrayIndex (Snapshot)
open TypedJoin (strings codec)
open TypedArrayFamily (Family Factory Features)
open TypedColumn (Built normalize image)
open DataViews (History Admits Encoding)
open TypedRange (Sequence sequence)

structure Observed (a : Snapshot) (xs : Column) (r : Format) (ns : List Number) (row : Row) : Prop where
  execute : ArrayCallback.Executes (Mapping.ops xs a r) (Mapping.live 0 []) Mapping.request
    (Mapping.complete xs.length (words r ns).reverse (Mapping.events 0 xs))
  recovery : (Mapping.live xs.length (words r ns).reverse).extra.2.reverse = words r ns
  equal : ∃ s, Ordered row s ∧
    Matches a r row.value ns (initial row.value) s.expected s.actual s.sep
  correct : ∀ s, Ordered row s → row.message = true →
    ∃ v units, Conversion.Exotic.Converts (convert row.value) Symbols.Constant.toPrimitive.id
       s.actual none (argument row.value) (.normal v,s.final) ∧
      codec.asText v = some (.normal units) ∧
      ArrayJoin.append (ascii "using: ") units = some s.label

def ready (p : Program) :=
  decide (p.raw.length ≤ 10) && !p.rows.isEmpty && p.rows.all (fun row => (run row).isSome)

def numerals : Column → Option (List Number)
  | [] => some []
  | .number n::xs => do return n::(← numerals xs)
  | _ => none

def project (xs : Column) (e : Element) : Option (List Number) := do
  let cells ← normalize e xs
  numerals cells

def check (xs : Column) (e : Element) := TypedColumn.ready true xs e && (project xs e).isSome
def verify (p : Program) := ready p && (Family.numeric.elements true).all (check p.raw)

variable {p : Program} {ns : List Number} {e : Element} {le : Bool} {log : History}
  {f : Factory} {xs : Column} {pick : Encoding}

theorem unwrapped (ok : numerals xs = some ns) : xs = ns.map Datum.number := by
  induction xs generalizing ns with
  | nil => cases ok;rfl
  | cons x xs ih =>
    cases x with
    | number n =>
      obtain ⟨tail,hit,rest⟩ := unpack ok
      cases rest
      exact congrArg (List.cons (.number n)) (ih hit)
    | _ => cases ok

theorem observed (ok : ready p = true) (build : Built true p.raw (ns.map Datum.number) e f le log)
    (allowed : Admits pick log) (r : Format) :
    Sequence (Observed (image true p.raw e f le pick log) p.raw r ns) p.rows := by
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have count := build.normalized.length
  have bound := Nat.le_trans (Nat.le_of_eq count) ok.1.1
  have size := build.sizeOf pick
  have present := TypedRange.indexed size bound (fun _ _ atI => build.read allowed atI)
  have reads := TypedJoin.readFrom (a:=image true p.raw e f le pick log) present
  rw [List.length_map] at count size bound
  refine sequence (fun row member => ?_)
  have success := (Values.checked_all _ _).mp ok.2 row member
  cases out : run row with
  | none => rw [out] at success;cases success
  | some steps =>
    have ran := ordered out
    exact ⟨Mapping.mapped ok.1.1 r reads count.symm,Mapping.recovered r ns,⟨steps,ran,
      matched r ran.ok bound size reads ran.width ran.expected ran.actual⟩,
      fun _ seen has => described has seen⟩
end JsProof.Test262.TypedJoinFormat
