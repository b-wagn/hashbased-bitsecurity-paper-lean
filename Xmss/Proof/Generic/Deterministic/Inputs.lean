import Xmss.Proof.Generic.Seeded.KeyDerivation
import VCVio.OracleComp.Constructions.SampleableType.Measure

open OracleComp OracleSpec ENNReal

namespace Xmss.Generic

variable [Code]

set_option backward.isDefEq.respectTransparency false

omit [Code] in
theorem randomizerHashInput_injective {p₁ p₂ : PublicParameter} {s₁ s₂ : MasterSeed}
    {e₁ e₂ : LeafIndex} {m₁ m₂ : Message} {a₁ a₂ : BitVec 32}
    (h : randomizerHashInput p₁ s₁ e₁ m₁ a₁ = randomizerHashInput p₂ s₂ e₂ m₂ a₂) :
    p₁ = p₂ ∧ s₁ = s₂ ∧ e₁ = e₂ ∧ m₁ = m₂ ∧ a₁ = a₂ := by
  unfold randomizerHashInput at h
  obtain ⟨hprefix, hm⟩ := List.append_inj' h (by simp [length_bytesLE])
  obtain ⟨hprefix, hs⟩ := List.append_inj' hprefix (by simp [length_bytesLE])
  obtain ⟨htweak, hp⟩ := List.append_inj' hprefix (by simp [length_bytesLE])
  have hf := fieldBytes_injective htweak
  have he : e₁ = e₂ := by
    apply Fin.ext
    have h := congrArg BitVec.toNat (congrArg TweakFields.leafIndex hf)
    simpa [LeafIndex, lifetime, BitVec.toNat_ofNat, Nat.mod_eq_of_lt e₁.isLt, Nat.mod_eq_of_lt e₂.isLt] using h
  exact ⟨bytesLE_injective 16 hp, bytesLE_injective 32 hs, he, bytesLE_injective 32 hm,
    congrArg TweakFields.position hf⟩

theorem randomizerHashInput_ne_keygenHashInput (p₁ p₂ : PublicParameter)
    (s₁ s₂ : MasterSeed) (leafIndex : LeafIndex) (message : Message) (trial : BitVec 32) (domain : KeygenDomain) :
    randomizerHashInput p₁ s₁ leafIndex message trial ≠ keygenHashInput p₂ domain s₂ := by
  intro h
  have := congrArg List.length h
  cases domain <;> simp [randomizerHashInput, keygenHashInput, fieldBytes, length_bytesLE] at this

/-- The tag fixes the seed offset: byte 9 for parameter derivation (tag 5), byte 25 otherwise.
Thus each input names at most one complete seed. Offsets are zero-based. -/
def DerivationSeedHit (input : HashInput) (seed : MasterSeed) : Prop :=
  (input.drop (if input[0]? = some 5 then 9 else 25)).take 32 = bytesLE 32 seed

theorem derivationSeedHit_keygen (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    DerivationSeedHit (keygenHashInput parameter domain seed) seed := by
  cases domain <;>
    simp [DerivationSeedHit, keygenHashInput, keygenDomainFields, tweakFields, fieldBytes, bytesLE,
      show (0 : UInt8) ≠ 5 by decide]

omit [Code] in
theorem derivationSeedHit_randomizer (parameter : PublicParameter) (seed : MasterSeed)
    (leafIndex : LeafIndex) (message : Message) (trial : BitVec 32) :
    DerivationSeedHit (randomizerHashInput parameter seed leafIndex message trial) seed := by
  simp [DerivationSeedHit, randomizerHashInput, fieldBytes, bytesLE,
    show (7 : UInt8) ≠ 5 by decide]

omit [Code] in
theorem derivationSeedHit_unique {input : HashInput} {left right : MasterSeed}
    (hl : DerivationSeedHit input left) (hr : DerivationSeedHit input right) : left = right :=
  bytesLE_injective 32 (hl.symm.trans hr)

omit [Code] in
theorem probEvent_derivationSeedHit_le (input : HashInput) :
    Pr{let x ← sampleMasterSeed}[(DerivationSeedHit input) x] ≤ 1 / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  classical
  by_cases hexists : ∃ seed, DerivationSeedHit input seed
  · obtain ⟨seed, hseed⟩ := hexists
    have hevent : DerivationSeedHit input = fun other => other = seed := by
      funext other
      exact propext ⟨fun h => derivationSeedHit_unique h hseed, fun h => h ▸ hseed⟩
    let := SampleableType.ofFintype MasterSeed
    have hsingleton : Pr{let x ← $ᵗ MasterSeed}[x = seed] = _ :=
      SampleableType.prEvent_uniformSample_eq_singleton seed
    rw [hevent, sampleMasterSeed, hsingleton, one_div]
    exact le_of_eq (congrArg (fun k : ℕ => (k : ℝ≥0∞)⁻¹) (Fintype.card_bitVec 256))
  · have hempty : DerivationSeedHit input = fun _ => False := by
      funext seed
      exact propext ⟨fun h => hexists ⟨seed, h⟩, False.elim⟩
    simp [hempty]

end Xmss.Generic
