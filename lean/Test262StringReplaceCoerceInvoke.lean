import Test262StringReplaceCoerceSetup

/-! Compute the two coercions once. Derive the full replacement
relation from them, including the abrupt completion before any match.
Both editions dispatch an object search argument identically. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceCoerce
open Objects
open Values (Number Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (numberProto objectId numbers Frame)

open Strings.Replacement (Request Dispatched)
open RegExpProtocol (Instance)

def convert (o : Strings.Ops State) (v i : ObjectId) (h : World) : Option (World × World) := do
  let (.normal _,t) ← Strings.toText o h (.object v) | none
  let (.typeError,u) ← Strings.toText o t (.object i) | none
  return (t,u)

def Sequence (o : Strings.Ops State) (v i : ObjectId) (h t u : World) :=
  ∃ s, Strings.Coerced o h (.object v) .string o.codec.asText (.normal s,t) ∧
    Strings.Coerced o t (.object i) .string o.codec.asText (.typeError,u)

theorem converted (ok : convert o v i h = some (t,u)) : Sequence o v i h t u := by
  obtain ⟨⟨c,_⟩,recv,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal s =>
    obtain ⟨⟨a,_⟩,bad,done⟩ := Assign.bind_some_iff.mp rest
    cases a with
    | typeError =>
      cases done
      exact ⟨s,Strings.coerce_iff.mp recv,Strings.coerce_iff.mp bad⟩
    | _ => cases done
  | _ => cases rest

def fallbackLib (i : ObjectId) (p : RegExpSyntax.Literal) :=
  {StringSplit.dispatch with strings := methods i (.literal p)}

def request (v i : ObjectId) (n : Number) : Request :=
  ⟨.once,.object v,.object i,.primitive (.number n)⟩

theorem dispatched {lib : Strings.Protocol.Ops State} {v i : ObjectId} {n : Number}
    (noHook : Strings.Protocol.run .tc39_3009 lib (request v i n).input h = some (.normal none,k))
    (bad : Sequence lib.strings v i k t u) :
    ∀ ed, Dispatched ed lib (request v i n) h ⟨.typeError,u,[]⟩ := by
  obtain ⟨s,recv,fail⟩ := bad
  intro ed
  refine ⟨k,Strings.Protocol.run_iff.mp ?_,.value recv (.typeError fail)⟩
  cases ed <;> exact noHook

def regexLib (i : ObjectId) (r : Instance) :=
  {StringPattern.matchesOps r with exec.strings := methods i .closure}

theorem replaced {lib : Objects.RegExpMatches.Ops State}
    (nonfn : RegExpReplace.callable lib t (.object i) = false)
    (bad : Sequence lib.exec.strings v i h t u) (id : ObjectId) :
    RegExpSubstitution.Applied lib h (.object id) (.object v) (.object i) (.typeError,u) := by
  obtain ⟨s,recv,fail⟩ := bad
  refine Outcome.Follows.normal recv (.typeError ?_)
  rw [RegExpReplace.Prepared,nonfn,ite_eq_right (by decide)]
  exact Outcome.Follows.typeError fail

def invoke (x : Invocation) (h : World) : Option World := do
  let i := x.ordinaryId
  match x.term with
  | .search p n =>
    let lib := fallbackLib i p
    let (.normal none,k) ← Strings.Protocol.run .tc39_3009 lib (request x.recv i n).input h | none
    let (_,u) ← convert lib.strings x.recv i k
    return u
  | .replacement r =>
    guard ((StringPatternReplace.hook r).check h)
    let lib := regexLib i r
    let (t,u) ← convert lib.exec.strings x.recv i h
    guard (decide (RegExpReplace.callable lib t (.object i) = false))
    return u

def Invoked (x : Invocation) (h u : World) :=
  match x.term with
  | .search p n =>
    let lib := fallbackLib x.ordinaryId p
    (∃ k t, Strings.Protocol.run .tc39_3009 lib (request x.recv x.ordinaryId n).input h =
        some (Completion.normal none,k) ∧ Sequence lib.strings x.recv x.ordinaryId k t u) ∧
    ∀ ed, Dispatched ed lib (request x.recv x.ordinaryId n) h ⟨.typeError,u,[]⟩
  | .replacement r =>
    let lib := regexLib x.ordinaryId r
    (StringPatternReplace.hook r).Read h ∧
    (∃ t, Sequence lib.exec.strings x.recv x.ordinaryId h t u ∧
      RegExpReplace.callable lib t (.object x.ordinaryId) = false) ∧
    RegExpSubstitution.Applied lib h (.object r.context.id) (.object x.recv)
      (.object x.ordinaryId) (.typeError,u)

theorem invoked (ok : invoke x h = some u) : Invoked x h u := by
  cases x with
  | mk v i term =>
    cases term with
    | search p n =>
      obtain ⟨⟨c,k⟩,hook,rest⟩ := Assign.bind_some_iff.mp ok
      cases c with
      | normal val =>
        cases val with
        | none =>
          obtain ⟨⟨t,_⟩,bad,done⟩ := Assign.bind_some_iff.mp rest
          cases done
          exact ⟨⟨k,t,hook,converted bad⟩,dispatched hook (converted bad)⟩
        | some => cases rest
      | _ => cases rest
    | replacement r =>
      obtain ⟨_,hook,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨t,_⟩,bad,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,nonfn,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      have ordinary := of_decide_eq_true (GeneratorMeta.guarded nonfn)
      exact ⟨RegExpMatch.Lookup.read (GeneratorMeta.guarded hook),⟨t,converted bad,ordinary⟩,
        replaced ordinary (converted bad) _⟩

end JsProof.Test262.StringReplaceCoerce
