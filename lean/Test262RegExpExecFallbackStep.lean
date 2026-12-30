import Test262RegExpExecSequence
import ObjectRegExpExecPlain

/-! A non-callable own exec does not hide the internal matcher
of a RegExp. The very same property value on a plain receiver
produces a TypeError instead. Resolve all borrowed method references
and check the actual dispatch path for both receivers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecFallback
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text Frame Created create created library)
open RegExpCallableResult (initial iteratorPath matchPath)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open Iteration
open Objects.RegExpMatches (Executed)
open RegExpUnit (external)
open Strings.Protocol (flags)
open RegExpMatchReject (put written)

def access (x : Frame) (t : World) :=
  RegExpFlags.access (library x).exec.getter (library x).flagsGetter (library x).exec.fuel
    t x.id flags

def fallback (x : Frame) (s : Text) (v : Objects.Value) (h : World) : Option World := do
  if resolve h matchPath && Strings.allowed s then
    let (.normal (.primitive (.text [])),u) ← access x h | none
    let (.normal f,t) ← RegExpExec.get (library x).exec u x.id execKey | none
    let lib := (library x).exec
    if f = v ∧ lib.strings.conversion.callable t f = false ∧ lib.branded t x.id = true then
      let (.normal _,w) ← lib.builtin t x.id s | none
      return w
    else none
  else none

structure Fallback (x : Frame) (s : Text) (v : Objects.Value) (h w : World) : Prop where
  lookup : Resolved h matchPath
  builtin : ∃ u t j, access x h = some (.normal (text []),u) ∧
    RegExpExec.Read (library x).exec u x.id execKey (.normal v,t) ∧
    (library x).exec.strings.conversion.callable t v = false ∧
    (library x).exec.branded t x.id = true ∧
    (library x).exec.builtin t x.id s = some (.normal j,w) ∧
    Executed (library x) h (.object x.id) (text s) (.normal (external j),w)

theorem used (ok : fallback x s v h = some w) : Fallback x s v h w := by
  unfold fallback at ok
  split at ok
  next yes =>
    obtain ⟨seen,valid⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨_,found,more⟩ := Assign.bind_some_iff.mp ok
    split at more
    next u =>
      obtain ⟨_,get,done⟩ := Assign.bind_some_iff.mp more
      split at done
      next f t =>
        dsimp only at done
        split at done
        next hit =>
          obtain ⟨rfl,no,brand⟩ := hit
          obtain ⟨_,ran,last⟩ := Assign.bind_some_iff.mp done
          split at last
          next =>
            cases last
            have read := RegExpExec.read_iff.mp get
            have step := RegExpExec.use_matcher read no brand ran
            exact ⟨resolved seen,_,_,_,found,read,no,brand,ran,
              RegExpExec.single_exec (ops := library x) valid (RegExpFlags.access_iff.mp found)
                (RegExpReset.text rfl _ _) rfl step⟩
          next => cases last
        next => cases done
      next => cases done
    next => cases more
  next => cases ok

def plain := RegExpMatches.ops none []
def literal (v : Objects.Value) := proto 0 [(execKey,.fresh v)]

def denied (s : Text) (v : Objects.Value) (h : World) : Option World := do
  if resolve h matchPath && Strings.allowed s then
    let (i,t) := h.allocate (literal v)
    if search t i flags plain.exec.fuel = some none ∧
        plain.exec.strings.conversion.callable t v = false then some t
    else none
  else none

structure Denied (s : Text) (v : Objects.Value) (h t : World) : Prop where
  lookup : Resolved h matchPath
  missing : ∃ i, h.allocate (literal v) = (i,t) ∧ h.node i = none ∧
    Search t i flags plain.exec.fuel none ∧
    RegExpExec.Read plain.exec t i execKey (.normal v,t) ∧
    plain.exec.strings.conversion.callable t v = false ∧ plain.exec.branded t i = false ∧
    Executed plain t (.object i) (text s) (.typeError,t)

theorem failed (ok : denied s v h = some t) : Denied s v h t := by
  unfold denied at ok
  split at ok
  next good =>
    obtain ⟨seen,valid⟩ := Bool.and_eq_true_iff.mp good
    dsimp only at ok
    split at ok
    next yes =>
      cases ok
      have absent := search_iff.mpr yes.1
      have node := h.node_allocate (literal v)
      have read : RegExpExec.Read plain.exec (h.allocate (literal v)).2 h.nodes.length
          execKey (.normal v,(h.allocate (literal v)).2) :=
        ⟨_,Search.own (n := 2) (d := .fresh v) node rfl,.data⟩
      exact ⟨resolved seen,_,rfl,h.allocate_fresh (literal v),absent,read,yes.2,rfl,
        RegExpExec.no_flags (ops := plain) valid absent
          (RegExpExec.no_matcher read yes.2 rfl s)⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpExecFallback
