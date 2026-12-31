import Test262ArgumentIteratorFramesOrigin

/-! The strict bit of the reused activation constructor chooses the unmapped layout only. The actual body is always sloppy. The non-simple first binding consumes the first value of the nested array, with no custom return method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

def params (q : Actuals) : ArgumentIsolation.Signature := ⟨q.unpack,["a","b","c"]⟩

def base (q : Actuals) := ArgumentIsolation.start (params q) [] q.heap q.values

def bindFirst (m : Frame) (v : V) : Frame :=
  {m with heap := DescriptorScripts.bindName m.heap "a" v}

def activate (q : Actuals) : Option Frame := do
  let m ← base q
  if q.unpack then return bindFirst m (← unpackOne m)
  return m

inductive Activated (q : Actuals) : Frame → Prop
  | mapped {m} : q.unpack = false → ArgumentIsolation.Entered (params q) [] q.heap q.values m →
      Activated q m
  | unmapped {m v} : q.unpack = true → ArgumentIsolation.Entered (params q) [] q.heap q.values m →
      Unpacked m v → Activated q (bindFirst m v)

theorem activated {q m} (ok : activate q = some m) : Activated q m := by
  unfold activate at ok
  obtain ⟨u,h,r⟩ := unpack ok
  cases eq : q.unpack with
  | false =>
    rw [eq] at r
    cases r
    exact .mapped eq (ArgumentIsolation.entered h)
  | true =>
    rw [eq] at r
    change (unpackOne u >>= fun v => some (bindFirst u v)) = _ at r
    obtain ⟨v,k,r⟩ := unpack r
    cases r
    exact .unmapped eq (ArgumentIsolation.entered h) (unpacked k)

theorem links {q m} (ok : Activated q m) :
    m.links = (if q.unpack then [] else [⟨"a",0⟩,⟨"b",1⟩,⟨"c",2⟩]) := by
  cases ok with
  | mapped _ h => exact ArgumentIsolation.aliases h
  | unmapped _ h _ => exact ArgumentIsolation.aliases h

end JsProof.Test262.ArgumentIteratorFrames
