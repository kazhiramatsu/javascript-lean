import Test262RegExpCompileAlias
import Test262RegExpSplitRealm
import Test262RegExpAccessorDefine

/-! A hidden tape in the existing split heap tracks the single mutable
RegExp source. The reserved tag cannot be a Script IdentifierName.
Only this object is recompiled. Each splitter has its own immutable
matcher and original source in RegExpMatchAll.Matcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileSplit
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpParts (Literal)
open RegExpSyntax (expression)
open Objects.RegExpRecompile (Runtime Memory Compiled require write write_iff)

def parseSource (s : Text) : Option Literal := do
  if RegExpMatch.simple s && s.length ≤ 32 then
    let cs ← RegExpFault.ascii s
    let (p,n,[]) ← expression false cs.length .empty 0 cs | none
    if n = 0 ∧ p.slots = [] then return ⟨s,⟨⟨p,0,false,false,false⟩,[]⟩⟩ else none
  else none

theorem parsed (hit : parseSource s = some p) :
    p.pattern = s ∧ p.parsed.flags = [] ∧ p.parsed.code.captures = 0 ∧
    RegExpMatch.simple s = true := by
  unfold parseSource at hit
  split at hit
  next yes =>
    obtain ⟨cs,_,next⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨x,n,r⟩,_,done⟩ := Assign.bind_some_iff.mp next
    cases r with
    | nil =>
      dsimp only at done
      split at done
      next => cases done;exact ⟨rfl,rfl,rfl,(Bool.and_eq_true_iff.mp yes).1⟩
      next => cases done
    | cons => cases done
  next => cases hit

def writeSource (h : World) (s : Text) : World :=
  {h with extra.locals := ⟨"[[OriginalSource]]",.primitive (.text s),false⟩ :: h.extra.locals}

def current (h : World) : Option Text :=
  match h.extra.locals with
  | ⟨"[[OriginalSource]]",.primitive (.text s),false⟩ :: _ => some s
  | _ => none

theorem remembered (h : World) (s : Text) :
    current (writeSource h s) = some s ∧ (writeSource h s).nodes = h.nodes := ⟨rfl,rfl⟩

def decode (h : World) := (current h).bind parseSource

def recompile : Runtime Literal State :=
  ⟨fun s f => if f.isEmpty then (parseSource s).map .valid else none,
    fun _ _ => none,StringScripts.getter⟩

def memory (h : World) (i : ObjectId) (p : Literal) : Memory Literal State :=
  ⟨h,fun j => if j = i then some ⟨p.pattern,[],p⟩ else none⟩

def update (h : World) (i : ObjectId) (s : Text) : Option World := do
  let p ← decode h
  let q ← parseSource s
  let (c,t) ← write recompile (memory h i p) i ⟨s,[],q⟩
  if c = .returned i then some (writeSource t.heap s) else none

def Updated (h : World) (i : ObjectId) (s : Text) (u : World) :=
  ∃ p q t, decode h = some p ∧ parseSource s = some q ∧
    Compiled recompile (memory h i p) (.object i) (.primitive (.text s)) .undef
      (.returned i,t) ∧ t.slots i = some ⟨s,[],q⟩ ∧ u = writeSource t.heap s ∧
    decode u = some q

theorem updated (ok : update h i s = some u) : Updated h i s u := by
  obtain ⟨p,old,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,good,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,t⟩,writeOk,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next result =>
    cases done
    rw [result] at writeOk
    have commit := write_iff.mp writeOk
    have idOk : require (memory h i p) (.object i) = some i := by
      simp only [require,memory,ite_true];rfl
    have valid : recompile.classify s [] = some (.valid q) := by
      change (parseSource _).map _ = _
      rw [good];rfl
    exact ⟨p,q,t,old,good,
      .branded idOk (.convert rfl (.normal rfl (.normal rfl (.valid valid commit)))),
      commit.committed.1,rfl,good⟩
  next => cases done

end JsProof.Test262.RegExpCompileSplit
