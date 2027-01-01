import FlowDescriptorsProbeWrite

/-!
The four standalone property probes. Looking up an unsupported target
or losing an argument to an exception blocks the probe. The writable
and configurable checks use the observed post-mutation state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}
variable {A : Type} {op : DescriptorScripts.Probe} {obj key arg : V} {extra : Option V}
  {target index input : DescriptorScripts.Expr} {optional : Option DescriptorScripts.Expr}

def observe (code : Code A) (test : A → Bool) : Code Unit := code.bind fun a => require (test a)

theorem observation {code : Code A} {f : Flow.Effect.Step Store A}
    (links : Implements sys code f) (test : A → Bool) :
    Matches sys (observe code test) (fun s => do
      let (x,t) ← f s
      guard (test x)
      return t) := by
  intro s t
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨x,u,hit,ok⟩
    obtain ⟨valid,rfl⟩ := Flow.ObjectEffect.require_iff.mp ok
    exact Assign.bind_some_iff.mpr ⟨_,links.mp hit,guard_then.mpr ⟨valid,rfl⟩⟩
  · intro hit
    obtain ⟨⟨x,u⟩,first,last⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨valid,done⟩ := guard_then.mp last
    cases done
    exact ⟨_,_,links.mpr first,Flow.ObjectEffect.require_iff.mpr ⟨valid,rfl⟩⟩

def probe (op : DescriptorScripts.Probe) (obj key arg : V) (extra : Option V) : Code Unit :=
  supply (fun h => receiver h obj) fun i =>
  supply (fun _ => asKey key) fun k =>
  follow (inspect fun h => accessible h i k) <|
  supply (fun h => h.node i) fun o =>
    match op with
    | .equal =>
      observe (.action (fun h => readKey h i k) "probe read unavailable")
        (fun v => Test262.Properties.same v arg)
    | .writable flag =>
      let other := Objects.Properties.truthy arg
      let desc := o.own k
      supply (fun _ => if other then asKey arg else some k) fun read =>
      guarded (other || desc.any (fun d => isWritable d == flag)) <|
      observe (writeTrial i k read desc.isSome extra) fun changed => changed == flag
    | .enumerable flag =>
      supply (fun _ => o.own k) fun d =>
      guarded (d.enumerable == flag) <|
      supply (fun h => enumerable h i k) fun observed => require (observed == flag)
    | .configurable flag =>
      supply (fun _ => o.own k) fun d =>
      guarded (d.configurable == flag) <|
      observe (.action (fun h => configurable h i k) "probe deletion unavailable")
        fun deleted => deleted == flag

theorem probe_iff :
    Runs sys (probe op obj key arg extra) h () t ↔ inspectProbe op h obj key arg extra = some t := by
  rw [probe,supply,Runs.read_iff,inspectProbe]
  cases receiver h obj with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some i =>
    dsimp only
    rw [supply,Runs.read_iff]
    cases asKey key with
    | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
    | some k =>
      dsimp only
      rw [follow_iff]
      have same {rest : Code Unit} :
          (∃ mid, Runs sys (inspect fun s => accessible s i k) h () mid ∧
            Runs sys rest mid () t) ↔ accessible h i k = true ∧ Runs sys rest h () t := by
        constructor
        · rintro ⟨_,ok,ran⟩
          obtain ⟨enabled,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp ok
          exact ⟨enabled,ran⟩
        · rintro ⟨enabled,ran⟩
          exact ⟨_,Flow.ObjectEffect.inspect_iff.mpr ⟨enabled,rfl⟩,ran⟩
      rw [same,supply,Runs.read_iff]
      apply Iff.trans _ guard_then.symm
      apply and_congr_right
      intro _
      cases h.node i with
      | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
      | some o =>
        cases op with
        | equal =>
          exact observation (Implements.action (fun s => readKey s i k) _)
            (fun v => Test262.Properties.same v arg)
        | writable flag =>
          have trial (other : Bool) := Matches.lookup (sys:=sys) (s:=h) (t:=t)
            (fun _ => if other then asKey arg else some k)
            (fun read => Matches.gate (other || (o.own k).any (fun d => isWritable d == flag)) <|
              observation (fun {_ _ _} => writeTrial_iff (i:=i) (k:=k) (read:=read)
                (had:=(o.own k).isSome) (value:=extra)) fun changed => changed == flag)
          cases Objects.Properties.truthy arg with
          | false => exact trial false
          | true => exact trial true
        | enumerable flag =>
          exact Matches.lookup (fun _ => o.own k) (fun d => Matches.gate (d.enumerable == flag) <|
            Matches.lookup (fun s => enumerable s i k) (fun observed =>
              show Matches sys (require (observed == flag))
                (fun s => do guard (observed == flag); return s) from
              fun {_ _} => Flow.ObjectEffect.require_iff.trans
                (Iff.trans (and_congr_right fun _ => (Option.some.injEq _ _).symm.to_iff)
                  guard_then.symm)))
        | configurable flag =>
          exact Matches.lookup (fun _ => o.own k) (fun d =>
            Matches.gate (d.configurable == flag) <|
            observation (Implements.action (fun s => configurable s i k) _)
              (fun deleted => deleted == flag))

def extraArg : Option DescriptorScripts.Expr → Code (Option V)
  | none => .done none
  | some e => normal (expr e) fun v => .done (some v)

theorem extra_iff :
    Runs sys (extraArg optional) h extra t ↔ optionalArgument h optional = some (extra,t) := by
  cases optional with
  | none => exact Implements.done _
  | some e =>
    rw [extraArg,Flow.ObjectEffect.normal_iff,optionalArgument]
    constructor
    · rintro ⟨_,_,hit,done⟩
      cases done
      exact Assign.bind_some_iff.mpr ⟨_,checkValue_iff.mpr (expr_iff.mp hit),rfl⟩
    · intro ok
      obtain ⟨⟨_,_⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact ⟨_,_,expr_iff.mpr (checkValue_iff.mp hit),.done⟩

def probeArgs (op : DescriptorScripts.Probe) (obj key arg : DescriptorScripts.Expr)
    (extra : Option DescriptorScripts.Expr) : Code Unit :=
  normal (expr obj) fun target => normal (expr key) fun k =>
  normal (expr arg) fun v => (extraArg extra).bind fun last => probe op target k v last

theorem probeArgs_iff : Runs sys (probeArgs op target index input optional) h () t ↔
    runProbe h op target index input optional = some t := by
  have tail (obj key arg : V) : Matches sys
      ((extraArg optional).bind fun last => probe op obj key arg last) (fun s => do
        let (last,u) ← optionalArgument s optional
        inspectProbe op u obj key arg last) := by
    intro s u
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,step,last⟩
      exact Assign.bind_some_iff.mpr ⟨_,extra_iff.mp step,probe_iff.mp last⟩
    · intro ok
      obtain ⟨⟨_,_⟩,step,last⟩ := Assign.bind_some_iff.mp ok
      exact ⟨_,_,extra_iff.mpr step,probe_iff.mpr last⟩
  exact Matches.operand target fun obj => Matches.operand index fun key =>
    Matches.operand input (tail obj key)

end JsProof.Test262.Descriptors
