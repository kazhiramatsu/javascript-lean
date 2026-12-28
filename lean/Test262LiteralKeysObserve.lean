import Test262LiteralKeysGenerator

/-!
Each access dispatches through an ordinary accessor descriptor on the published receiver. Request results are taken from the generator queue in source order. The two for initializers run in different object literals but share the assignable variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)
open Classes.WithComputed (Prim keyOf)
structure Result where
  heap : Store
  probes : List Probe

def stored (h : Store) : Option ObjectId := do
  let .object i := h.extra.visible | none
  pure i

def exposeNow (strict : Bool) (h : Store) (xs : List Instr) : Option Store := do
  let (.completed .undef,t) ← start strict h (xs ++ [.publish,.finish false]) | none
  pure t

def getter (h : Store) (name : Text) : Option (V × Store) := do
  let i ← stored h
  let .accessor (some _) .. ← LiteralMethod.own h i (.string name) | none
  let (.normal v,t) ← Objects.get calls h i (.string name) (.object i) h.nodes.length | none
  guard t.extra.valid
  pure (v,t)

def setter (h : Store) (name : Text) (v : V) : Option Store := do
  let i ← stored h
  let .accessor _ (some _) .. ← LiteralMethod.own h i (.string name) | none
  let (.normal true,t) ← Objects.set calls h i (.string name) v (.object i) h.nodes.length | none
  guard t.extra.valid
  pure t

theorem read_receiver {h name v t} (ok : getter h name = some (v,t)) :
    ∃ i, stored h = some i ∧ Objects.Get calls h i (.string name) (.object i)
      h.nodes.length (.normal v,t) ∧ t.extra.valid = true := by
  obtain ⟨i,ref,ok⟩ := unpack ok
  obtain ⟨d,_,ok⟩ := unpack ok
  cases d with
  | accessor a =>
    cases a with
    | some f =>
      obtain ⟨⟨r,u⟩,found,ok⟩ := unpack ok
      cases r with
      | normal =>
        obtain ⟨_,valid,ok⟩ := unpack ok
        cases ok
        exact ⟨i,ref,Objects.get_iff.mpr found,GeneratorMeta.guarded valid⟩
      | _ => cases ok
    | none => cases ok
  | data => cases ok

theorem write_receiver {h name v t} (ok : setter h name v = some t) :
    ∃ i, stored h = some i ∧ Objects.Set calls h i (.string name) v (.object i)
      h.nodes.length (.normal true,t) ∧ t.extra.valid = true := by
  obtain ⟨i,ref,ok⟩ := unpack ok
  obtain ⟨d,_,ok⟩ := unpack ok
  cases d with
  | accessor _ a =>
    cases a with
    | some f =>
      obtain ⟨⟨r,u⟩,found,ok⟩ := unpack ok
      cases r with
      | normal b =>
        cases b with
        | true =>
          obtain ⟨_,valid,ok⟩ := unpack ok
          cases ok
          exact ⟨i,ref,Objects.set_iff.mpr found,GeneratorMeta.guarded valid⟩
        | false => cases ok
      | _ => cases ok
    | none => cases ok
  | data => cases ok

def has (strict : Bool) (getName setName actual expected written final : Text) : Option Result := do
  let (e,h) := (initial {}).allocate {}
  let t ← exposeNow strict h [.put (.member e getName) (.getter actual)]
  let (v,t) ← getter t (ascii "false")
  let t := assign t v
  let first := Probe.same t.extra.shared (text expected)
  let t ← exposeNow strict t [.put (.member e setName) .setter]
  let t ← setter t (ascii "false") (text written)
  pure ⟨t,[first,.same t.extra.shared (text final)]⟩

def accessSupply (strict : Bool) (first second read : Text) : Option Store := do
  let (it,h) ← create (initial {}) (ascii "g") [.pause .undef (some (.getter read)),
    .pause .undef (some .setter),.publish,.finish false]
  let (_,it,h) ← next strict h it .undef false
  let (_,it,h) ← next strict h it (.text first) false
  let (_,_,h) ← next strict h it (.text second) true
  pure h

def accessor (strict : Bool) (name first second field1 field2 read expected write last : Text)
    (generator : Bool) : Option Result := do
  let h ← if generator then accessSupply strict first second read
    else exposeNow strict (initial {outer := name}) [.put .identifier (.getter read),.put .identifier .setter]
  let (v,t) ← getter h field1
  let t ← setter t field2 (text write)
  pure ⟨t,[.same v (text expected),.same t.extra.shared (text last)]⟩

def own (h : Store) (name : Text) : Option Bool := do
  pure (LiteralMethod.own h (← stored h) (.string name)).isSome

def binding (strict gen : Bool) (value label : Text) : Option Result := do
  let h ← exposeNow strict (initial {outer := value}) [.put .identifier (.method gen)]
  pure ⟨h,[.truth (← own h label)]⟩

def viaYield (strict gen : Bool) (outer sent absent label : Text) : Option Result := do
  let h := initial {outer,visible := .primitive .null}
  let (it,h) ← create h [] [.pause .undef (some (.method gen)),.publish,.finish false]
  let (_,it,h) ← next strict h it .undef false
  let before := h.extra.visible
  let (_,_,t) ← next strict h it (.text sent) true
  pure ⟨t,[.same before (.primitive .null),.truth (!(← own t absent)),.truth (← own t label)]⟩

def expression (strict : Bool) (a b c : Nat) (d : Text) (x y z : Nat) (w : Text) : Option Result := do
  let (it,h) ← create (initial {}) (ascii "g") [.pause (.natural a) (some (.value (num b))),
    .put (.primitive (.text (ascii "a"))) (.value (text d)),.pause (.natural c) none,.finish true]
  let (first,it,h) ← next strict h it .undef false
  let (second,it,h) ← next strict h it .undef false
  let (.object o,_,h) ← next strict h it .undef true | none
  let v ← LiteralMethod.value h o (.string (← nameOf .undef))
  let u ← LiteralMethod.value h o (key "a")
  pure ⟨h,[.same first (num x),.same second (num y),.same v (num z),.same u (text w)]⟩

end JsProof.Test262.LiteralKeys
