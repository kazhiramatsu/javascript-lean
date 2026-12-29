import Test262TypedOtherSetContract

/-!
Each fragment is a complete run of statements ending at a semicolon
(or only whitespace). The exact separator is two line feeds. Forbid
comments, regular expressions and escapes so no delimiter inside a
message or continuation can cross a fragment. In particular, a decoded
escape cannot synthesize a Use Strict Directive. Message spelling is
irrelevant except for the empty String, the directive and the requested
factory. Keep those three tokens distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open TypedArrayStates (callbackId)
open TypedArrayWrite (Layout State fromHeap fromView)
open TypedCallback (Parts)
open TypedCallback.Read (same raises nat)

abbrev Tokens := Lex.Tokens

def pack (t : Lex.Token) : Lex.Token :=
  match t.kind with
  | .text s =>
    if s = [] ∨ s = ascii "use strict" ∨ s = ascii "passthrough"
    then ⟨t.kind,0,t.line⟩ else ⟨.text [0],0,t.line⟩
  | _ => ⟨t.kind,0,t.line⟩

def fragment (s : String) : Option Tokens := do
  guard ((bytes s).all fun c => c != '/' && c != '\\')
  let .ok ts := KeyedScan.lexAll s | none
  match ts.getLast? with
  | some ⟨.semi,_,_⟩ | none => return ts.map pack
  | _ => none

inductive Scanned : String → Tokens → Prop where
  | leaf : fragment s = some ts → Scanned s ts
  | join : Scanned a xs → Scanned b ys → Scanned (a ++ "\n\n" ++ b) (xs ++ ys)

structure Input where
  raw : String
  tokens : Tokens
  bound : Scanned raw tokens

def leaf (s : String) (ts : Tokens) (ok : fragment s = some ts) : Input :=
  ⟨s,ts,.leaf ok⟩

def join (s : String) (x y : Input) (eq : x.raw ++ "\n\n" ++ y.raw = s) : Input :=
  ⟨s,x.tokens ++ y.tokens,by rw [← eq];exact .join x.bound y.bound⟩

def lexAll (s : String) : Option Tokens := do
  let chunks ← (s.splitOn "\n\n").mapM fragment
  return chunks.flatten

structure Program where
  big : Bool
  loop : Bool
  cases : List Trial
  outside : List Trial
  calls : Nat
  deriving Repr, Lean.ToExpr
end JsProof.Test262.TypedOtherSet
