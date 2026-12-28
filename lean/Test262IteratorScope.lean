import Test262IteratorScopeLoop

/-!
Every accepted script starts by resolving the original null-prototype
object. It observes the live property descriptors in source order.
Test the optional hasOwnProperty denial against the resulting heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)
open Iteration
open IteratorMembers (start scope listId scopeKey protoId)

def Program.finalKey : Program → Option Text
  | .listed .. => none
  | .loop _ _ _ _ k => some k

def Program.run (p : Program) : Option History := do
  guard (!p.checks.isEmpty)
  let final ← check [] p.checks
  if let some k := p.finalKey then guard (remaining final k).isNone
  return final

def Program.both (p : Program) := p.run.isSome

structure Passed (p : Program) (z : History) : Prop where
  basis : IteratorMembers.Roots start
  resolved : IteratorMembers.Reads start protoId scopeKey (.object listId)
  nullProto : scope.prototype = none
  nonempty : p.checks.isEmpty = false
  traversal : p.iterated
  replay : check [] p.checks = some z
  complete : ∃ t o, Series start.heap p.checks t ∧ Current t z o ∧
    ∀ k, p.finalKey = some k → o.own (.string k) = none

variable {p : Program} {z h : History}

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨_,used,rest⟩ := unpack ok
    have nonempty : (!p.checks.isEmpty) = true := guarded used
    rw [Bool.not_eq_true'] at nonempty
    obtain ⟨final,walk,tail⟩ := unpack rest
    obtain ⟨t,o,steps,cur⟩ := executed initial walk
    cases last : p.finalKey with
    | none =>
      rw [last] at tail
      cases tail
      refine ⟨IteratorMembers.roots _ _,IteratorMembers.scope_holder.1,rfl,nonempty,
        p.exhaustive,walk,t,o,steps,cur,?_⟩
      intro k hit;rw [last] at hit;cases hit
    | some k =>
      rw [last] at tail
      obtain ⟨_,valid,eq⟩ := unpack tail
      cases eq
      refine ⟨IteratorMembers.roots _ _,IteratorMembers.scope_holder.1,rfl,nonempty,
        p.exhaustive,walk,t,o,steps,cur,?_⟩
      intro x hit
      cases Option.some.inj (hit.symm.trans last)
      rw [cur.fields]
      exact Option.isNone_iff_eq_none.mp (guarded valid)
  · intro cert
    obtain ⟨_,_,_,cur,final⟩ := cert.complete
    rw [Program.run,cert.nonempty]
    refine repack (x:=()) rfl (repack cert.replay ?_)
    cases last : p.finalKey with
    | none => rfl
    | some k =>
      have absent := final k last
      rw [cur.fields] at absent
      change ((guard (remaining z k).isNone : Option Unit) >>= fun _ => some z) = some z
      rw [absent]
      rfl

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.IteratorScope
