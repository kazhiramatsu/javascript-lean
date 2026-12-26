import ObjectAccess
import ObjectKeys

/- Deterministic probes of the ordinary-object operations. The Test262
   section describes individual call sites under built-ins/Reflect. It
   does not parse JavaScript or execute an entire test in Lean. -/
set_option backward.match.sparseCases false

open JsProof.Values JsProof.Objects
private abbrev Model := Heap (List String)
private def str (s : String) := Key.string (s.toList.map Char.toNat)
private def text (s : String) := Value.primitive (.text (s.toList.map Char.toNat))
private def num (n : Nat) := Value.primitive (.number (Number.ofNat n))
private def flag (b : Bool) := Value.primitive (.flag b)
private def self := Value.object 0
private def other := Value.object 2

private def units (s : List Nat) := "str:" ++ String.intercalate "," (s.map toString)
private def encodeKey : Key → String
  | .symbol i => "sym:" ++ toString i
  | .string s => units s

private def encode : Value → String
  | .primitive .undef => "undefined"
  | .primitive .null => "null"
  | .primitive (.flag b) => toString b
  | .primitive (.big n) => toString n ++ "n"
  | .primitive (.number n) => "num:" ++ toString n.bits.toNat
  | .primitive (.text s) => units s
  | .symbol i => "sym:" ++ toString i
  | .object i => "obj:" ++ toString i

private def bit (b : Bool) := if b then "1" else "0"

private def desc : Option Descriptor → String
  | none => "~"
  | some (.data v w e c) => "d" ++ bit w ++ bit e ++ bit c ++ "=" ++ encode v
  | some (.accessor g s e c) => "a" ++ bit g.isSome ++ bit s.isSome ++ bit e ++ bit c

private def snapshot (h : Model) (key : Key) (receiver : Value) : String :=
  let node id := match h.node id with
    | none => "dangling"
    | some o => (if o.extensible then "+" else "-") ++ desc (o.own key)
  let parent := match (h.node 0).bind Object.prototype with
    | none => "_"
    | some id => node id
  let recv := match receiver with
    | .object 0 => "_"
    | .object i => node i
    | _ => "_"
  String.intercalate "/" [node 0,parent,recv]

private def observed : Completion Value → String
  | .normal v => "return:" ++ encode v
  | .typeError => "throw:TypeError"
  | .throwValue v => "throw:" ++ encode v

private def row (label op : String) (call : Calls (List String)) (h : Model) (key : Key)
    (receiver : Value) (rhs : Value := .undef) : String :=
  let result := match op with
    | "get" => get call h 0 key receiver h.nodes.length
    | "set" => (JsProof.Objects.set call h 0 key rhs receiver h.nodes.length).map (Outcome.map flag)
    | _ => strictSet call h 0 key rhs receiver h.nodes.length
  match result with
  | none => label ++ ": incomplete"
  | some (out,changed) =>
    String.intercalate "\t" [label,op,encodeKey key,encode receiver,encode rhs,
      snapshot h key receiver,observed out,snapshot changed key receiver,
      if changed.extra.isEmpty then "_" else String.intercalate "|" changed.extra]

private def keysRow (label : String) (o : Object) : String :=
  String.intercalate "\t" [label,"ownKeys",
    if o.ownKeys.isEmpty then "_" else String.intercalate "/" (o.ownKeys.map encodeKey)]

private def addKeys (keys : List Key) : Object :=
  keys.foldl (fun o k => o.put k (.fresh (num 42))) {}

-- A strict callback observes this and the exact argument count. Profiles
-- 6, 7 and 8 change the target before throwing or returning normally.
private def callback (profile : Nat) (key : Key) : Calls (List String) :=
  fun id recv args h =>
    let log := String.intercalate ":" ([toString id,encode recv] ++ args.map encode)
    let next := { h with extra := h.extra ++ [log] }
    let changed := match h.node 0 with
      | some target => next.setNode 0 (target.put key (.fresh (.symbol 2)))
      | none => next
    match profile with
    | 6 => (.throwValue (.symbol 1),changed)
    | 7 => (.typeError,changed)
    | _ => (.normal (if id == 11 then recv else flag false),if profile == 8 then changed else next)

private def targetEntry : Nat → Option Descriptor
  | 0 => none
  | 1 => some (.fresh (num 42))
  | 2 => some (.data (num 42) false true false)
  | 3 => some (.accessor (some 11) none false true)
  | 4 => some (.accessor none (some 12) false true)
  | 5 => some (.accessor none none false false)
  | _ => some (.accessor (some 11) (some 12) false true)

private def receiverCase (key : Key) : Nat → Value × Object
  | 0 => (self,{})
  | 1 => (other,{})
  | 2 => (other,{ extensible := false })
  | 3 => (other,{ properties := [(key,.data (num 43) false false true)] })
  | 4 => (other,{ extensible := false, properties := [(key,.data (num 43) true false false)] })
  | 5 => (other,{ properties := [(key,.accessor (some 13) (some 14) false true)] })
  | 6 => (flag false,{})
  | 7 => (.primitive (.text [0xD83D,0xDE00]),{})
  | 8 => (.symbol 1,{})
  | 9 => (.undef,{})
  | _ => (.object 1,{})

private def fixture (key : Key) (entry : Option Descriptor) (inherited : Bool)
    (otherObj : Object := {}) : Model :=
  let owner : Object := match entry with
    | none => {}
    | some d => { properties := [(key,d)] }
  let target : Object := if inherited then { prototype := some 1 } else owner
  ⟨[target,if inherited then owner else {},otherObj],[]⟩

private def fixedRows : IO Unit := do
  for profile in List.range 10 do
    for inherited in [false,true] do
      for recv in List.range 11 do
        for key in [str "x",Key.string [0xD800],Key.symbol 1] do
          let (this,extra) := receiverCase key recv
          let raw := fixture key (targetEntry profile) inherited extra
          let h := if profile == 9 && inherited then
            raw.setNode 0 {
              prototype := some 1
              properties := [(key,.data (.primitive (.number .negZero)) false false false)] }
            else raw
          let name := "fixed/" ++ toString profile ++ "/" ++ bit inherited ++ "/" ++ toString recv
          let run op rhs := row name op (callback profile key) h key this rhs
          IO.println (run "get" .undef)
          for value in [num 42,Value.primitive (.number .negZero),other,Value.symbol 2] do
            IO.println (run "set" value)
            if recv == 0 then IO.println (run "strict" value)
  let keys := [Key.symbol 2,str "01",str "4294967295",str "10",str "2",str "-0",str "0",
    Key.string [0xD800],str "4294967294",Key.symbol 1,str "a"]
  let data := addKeys keys
  IO.println (keysRow "fixed/order" data)
  let moved := (data.erase (str "01")).put (str "01") (.fresh .undef)
  IO.println (keysRow "fixed/reinsert" (moved.put (str "-0") (.fresh .undef)))
  IO.println (keysRow "fixed/symbol" ((data.erase (.symbol 2)).put (.symbol 2) (.fresh .undef)))

-- One observation per original Reflect call. Only the requested key,
-- trace-relevant prototype and receiver are modeled. Test262Error is
-- represented by a distinct object token local to the operation.
private def suiteCall : Calls (List String) :=
  fun id this _ h =>
    match id with
    | 20 => (.normal (text "foo"),h)
    | 21 =>
      let value := match this with
        | .object i => match (h.node i).bind (fun o => o.own (str "y")) with
          | some (.data v ..) => v
          | _ => .undef
        | _ => .undef
      (.normal value,h)
    | 22 => (.throwValue (.object 9),h)
    | 23 => (.normal (flag false),h)
    | _ => (.normal .undef,h)

private def suiteLabel (op file : String) (i : Nat) :=
  "test262/" ++ op ++ "/" ++ file ++ ".js#" ++ toString i

private def suiteGet (file : String) (i : Nat) (k : Key) (d : Option Descriptor)
    (inherited := false) (recv := self) (extra : Object := {}) : String :=
  row (suiteLabel "get" file i) "get" suiteCall (fixture k d inherited extra) k recv

private def suiteSet (file : String) (i : Nat) (d : Option Descriptor)
    (rhs := num 42) (recv := self) (extra : Object := {}) (inherited := false)
    (k := str "p") : String :=
  row (suiteLabel "set" file i) "set" suiteCall (fixture k d inherited extra) k recv rhs

private def suiteRows : List String :=
  let data n := some (Descriptor.fresh (num n))
  let getter id := some (Descriptor.accessor (some id) none false false)
  let setter id := some (Descriptor.accessor none (some id) false false)
  let withY : Object := { properties := [(str "y",.fresh (num 42))] }
  let withSet : Object := { properties := [(str "p",.accessor none (some 23) false false)] }
  let immutable := Descriptor.data (num 42) false false false
  let large := [str "12345678900",str "b",str "1",str "a",str "9007199254740991",
    Key.symbol 3,str "12345678901",str "4294967294",str "4294967295"]
  let order file i := keysRow (suiteLabel "ownKeys" file i)
  [
    suiteGet "return-value" 0 (str "p1") (some (.fresh (text "value 1"))),
    suiteGet "return-value" 1 (str "p2") (some (.accessor none none false false)),
    suiteGet "return-value" 2 (str "p3") (getter 20),
    suiteGet "return-value" 3 (str "p") (data 42) true,
    suiteGet "return-value" 4 (str "u") none true,
    suiteGet "return-value-from-receiver" 0 (str "x") (getter 21) false other withY,
    suiteGet "return-value-from-receiver" 1 (str "x") (getter 21) true other withY,
    suiteGet "return-value-from-symbol-key" 0 (.symbol 1) (data 42),
    suiteGet "return-abrupt-from-result" 0 (str "p1") (getter 22),
    suiteGet "return-abrupt-from-result" 1 (str "p1") (getter 22) true,
    suiteSet "call-prototype-property-set" 0 (setter 24) (inherited := true),
    suiteSet "creates-a-data-descriptor" 0 none,
    suiteSet "creates-a-data-descriptor" 1 none (num 43) other,
    suiteSet "different-property-descriptors" 0 none (num 42) other withSet,
    suiteSet "different-property-descriptors" 1 (data 43) (num 42) other withSet,
    suiteSet "receiver-is-not-object" 0 (data 42) (num 43) (text "receiver is a string"),
    suiteSet "return-abrupt-from-result" 0 (setter 22) (k := str "p1"),
    suiteSet "return-abrupt-from-result" 1 (setter 22) (inherited := true) (k := str "p1"),
    suiteSet "return-false-if-receiver-is-not-writable" 0 (some immutable) (num 43),
    suiteSet "return-false-if-target-is-not-writable" 0 none (num 43) other
      { properties := [(str "p",immutable)] },
    suiteSet "set-value-on-accessor-descriptor-with-receiver" 0 (setter 23) (recv := other),
    suiteSet "set-value-on-accessor-descriptor" 0 (setter 23),
    suiteSet "set-value-on-data-descriptor" 0 (data 43),
    suiteSet "set-value-on-data-descriptor" 1 (data 43) (num 42) other
      { properties := [(str "p",.fresh (num 44))] },
    suiteSet "symbol-property" 0 none (k := .symbol 1),
    suiteSet "symbol-property" 1 (data 43) (num 42) other
      { properties := [(.symbol 1,.fresh (num 44))] } (k := .symbol 1),
    order "return-array-with-own-keys-only" 0
      { (addKeys [str "p1",str "p2",str "p3"]) with prototype := some 1 },
    order "return-empty-array" 0 {},
    order "return-empty-array" 1 ((addKeys [str "d"]).erase (str "d")),
    order "return-on-corresponding-order" 0
      (addKeys [str "p1",str "p2",.symbol 1,.symbol 2,str "2",str "0",str "1"]),
    order "return-on-corresponding-order-large-index" 0
      { properties := large.map (fun k => (k,.fresh (flag true))) },
    order "return-on-corresponding-order-large-index" 1 (addKeys large)
  ]

def main : IO Unit := do
  fixedRows
  for line in suiteRows do IO.println line
