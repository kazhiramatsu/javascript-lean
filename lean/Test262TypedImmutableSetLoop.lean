import Test262TypedImmutableSetProbe

/-!
Program order for attempts. The array element expression used as
an argument is evaluated once during table construction. Every
attempt then starts from this same snapshot. Reflect.set invokes the
view directly with the chosen receiver. The assignment uses the
receiver as its base and can reach the view by prototype lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayIndex (Classified Snapshot Valid)
open TypedArrayWrite (fromView fromHeap)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open Assign (indexKey)
open TypedImmutableIndex (descriptor)
open TypedArrays.Immutable (World)
open TypedImmutableGate (full Prepared column Converted Built)

def Argument.read (a : Snapshot) : Argument → V
  | .first => a.value 0
  | .text s => .primitive (.text s)
  | .spy => .object 6

def Argument.Loaded (a : Snapshot) : Argument → Prop
  | .first => TypedArrayIndex.fetch calls a (base []) (indexKey 0) (.object 3) 1 =
      some (.normal (a.value 0),base [])
  | _ => True

variable {locked : Protection} {a : Snapshot}

theorem Target.loaded (t : Target locked a) (v : Argument) : v.Loaded a := by
  cases v with
  | text | spy => trivial
  | first =>
    obtain ⟨count,size,lo,_⟩ := t.width
    have k := TypedSearch.key_proof (show 0 < 10 by decide)
    have valid := k.valid _ _ size (Nat.lt_of_lt_of_le (show 0 < 2 by decide) lo)
    exact (TypedArrayIndex.present (a:=a) k.canonical valid (base []) 1).2.2 calls (.object 3)

def Refused (locked : Protection) (a : Snapshot) (log : Column) (r : Row)
    (start chain : Bool) : Prop :=
  let q := r.input
  let after := q.push log
  let s := fromHeap a (base after)
  Turn q.raw log q.code.key after ∧
  ∀ (hook : TypedArrayWrite.Primitive Column) (invoke : Calls Column),
    TypedImmutableIndex.send locked hook invoke (fromView a) s 2 (Origin start)
      q.code.key (r.value.read a) (.object (Origin chain)) = some (.normal false,s)

theorem refused (t : Target locked a) {r : Row} (ok : r.input.accept = true)
    (log : Column) (start chain : Bool) : Refused locked a log r start chain := by
  obtain ⟨_,route,_⟩ := r.input.code.classified
  exact ⟨Input.key ok log,fun hook invoke => TypedImmutableIndex.blocked
    (t.path start _ r.input) route t.immutable hook invoke _ _⟩

def Row.before (r : Row) (reflect : Bool) (log : Column) :=
  if reflect then r.input.push log else log

def Row.next (r : Row) (reflect : Bool) (log : Column) :=
  r.input.push (r.before reflect log)

def effect (strict : Bool) : Objects.Completion Unit :=
  if strict then .typeError else .normal ()

structure Tried (locked : Protection) (a : Snapshot) (reflect strict chain : Bool)
    (log : Column) (r : Row) : Prop where
  before : Probe locked a log r.input false r.input.code.hit.isSome
  reflectCall : reflect = true → Refused locked a log r false chain
  denied : Refused locked a (r.before reflect log) r chain chain
  assigned : Compound.setResult strict (.normal false,base (r.next reflect log)) =
    (effect strict,base (r.next reflect log))
  after : Probe locked a (r.next reflect log) r.input false r.input.code.hit.isSome
  missing : chain = true → Probe locked a (r.next reflect log) r.input true false

inductive Loop (locked : Protection) (a : Snapshot) (reflect strict chain : Bool) :
    Column → List Row → Column → Prop where
  | nil : Loop locked a reflect strict chain log [] log
  | cons : Tried locked a reflect strict chain log r →
      Loop locked a reflect strict chain (r.next reflect log) rs done →
      Loop locked a reflect strict chain log (r::rs) done

def events (reflect : Bool) : Column → List Row → Column
  | log,[] => log
  | log,r::rs => events reflect (r.next reflect log) rs

theorem ran (t : Target locked a) (reflect strict chain : Bool) {rows : List Row}
    (ok : rows.all (fun r => r.input.accept) = true) (log : Column) :
    Loop locked a reflect strict chain log rows (events reflect log rows) := by
  induction rows generalizing log with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .cons ⟨probe_view t ok.1 log,fun _ => refused t ok.1 log false chain,
      refused t ok.1 _ chain chain,by cases strict <;> rfl,
      probe_view t ok.1 _,fun _ => probe_child _ _ ok.1 _⟩ (ih ok.2 _)
end JsProof.Test262.TypedImmutableSet
