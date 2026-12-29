import Test262TypedImmutableDefineRead
import Test262TypedImmutableDefineProbe
import Test262IteratorFragments

/-!
Admit exactly one source family of decimal digit pairs headed by "0"
and one single-digit string replacement. The second replacement is always
negative zero. All constructors, all masks, both possible byte orders
and both branches of the optional Reflect guard are quantified.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Objects.Properties (Fields)
open Assign (indexKey)
open Assignments (ascii)
open TypedImmutableIndex (frozen)

open TypedArrayResize (format)
open TypedImmutableGate (selected selection column usable)
open IteratorFragments (Spells Chunk)

def verify (p : Program) :=
  (match p.source,p.alternate with
    | [.text [48],_],[x] => decide (48 ≤ x ∧ x ≤ 57)
    | _,_ => false) && p.source.all usable

structure Complete (locked : Protection) (a : Snapshot) (b : Bool) (s : Text) : Prop where
  initial : readBack locked a b
  count : copies.length = 16 ∧ changes.length = 24 ∧ failures.length = 92
  copied : ∀ reflect, ∀ m ∈ copies, Probe locked a m unchanged b s reflect false
  rejected : ∀ reflect, ∀ m ∈ copies, ∀ d ∈ denied m,
    d.touch = true ∧ d.overlap m = false ∧ Probe locked a m d b s reflect true

def Ran (p : Program) (le : Bool) (e : Element) : Prop :=
  ∃ xs, Converted e p.source xs ∧ ∃ w, Prepared e le xs w ∧
    Complete w.locked ⟨full e xs.length 1,le,w.bytes⟩ (format e).big p.alternate

def Passed (p : Program) :=
  ∀ (flags : Features), flags.immutable = true → selected flags = [.immutable] ∧
    ∀ le enabled, Visits (Ran p le) (Family.all.elements enabled)

theorem complete {locked : Protection} {a : Snapshot} {b : Bool} {s : Text}
    (init : Start locked a b) (alt : Allowed (.primitive (.text s))) :
    Complete locked a b s := by
  refine ⟨init.inspect,counts,fun reflect m _ => probe init alt m unchanged reflect,?_⟩
  intro reflect m _ d selected
  have guard := (List.mem_filter.mp selected).2
  rw [Bool.and_eq_true,Bool.not_eq_true'] at guard
  have trace := probe init alt m d reflect
  rw [guard.1] at trace
  exact ⟨guard.1,guard.2,trace⟩

theorem form {p : Program} (ok : verify p = true) :
    (∃ u, p.source = [.text [48],u]) ∧ Allowed (.primitive (.text p.alternate)) ∧
    p.source.all usable = true := by
  unfold verify at ok
  obtain ⟨shape,g⟩ := Bool.and_eq_true_iff.mp ok
  split at shape
  next u x eq eq' =>
    rw [decide_eq_true_eq] at shape
    exact ⟨⟨_,eq⟩,by rw [eq'];exact ⟨_,.digit shape.1 shape.2⟩,g⟩
  next => cases shape

theorem runs {p : Program} (ok : verify p = true) (le : Bool) (e : Element) : Ran p le e := by
  obtain ⟨⟨u,shape⟩,alt,g⟩ := form ok
  have exact := TypedImmutableGate.encodes g e
  have small : (column e p.source).length ≤ 10 := by
    rw [column,List.length_map,shape]
    exact show 2 ≤ 10 by decide
  have read : atIndex (column e p.source) 0 = some (scalar e 0) := by rw [shape];rfl
  obtain ⟨_,built⟩ := build exact small le 0
  obtain ⟨w,ready⟩ := prepare built small
  exact ⟨_,TypedImmutableGate.converted g e,w,ready,complete (start ready read) alt⟩

theorem sound {p : Program} (ok : verify p = true) : Passed p :=
  fun _ yes => ⟨selection yes,fun le _ => TypedArrayFamily.visits_iff.mpr fun e _ => runs ok le e⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

namespace Staged

structure Certificate (s : String) where
  tree : Chunk read true s
  program : Program
  parsed : grouped tree.items = some program
  tested : verify program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Passed p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parsed,
    sound cert.tested⟩
end Staged
end JsProof.Test262.TypedImmutableDefine
