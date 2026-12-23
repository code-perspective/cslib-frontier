/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.IoT.AuthKEMSecurity
public import CslibFrontier.Crypto.Protocols.IoT.CBOR
public import CslibFrontier.Crypto.Protocols.IoT.Counterexamples
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCEfficiency
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSpec
public import CslibFrontier.Crypto.Protocols.IoT.Efficiency
public import CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESecurity
public import CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESpec
public import CslibFrontier.Crypto.Protocols.IoT.SHA256Suite

/-!
# IoT Security Protocols: RFC 9528 EDHOC, `AuthKEM-EDHOC`, and RFC 10021 Group OSCORE

Umbrella module re-exporting the deterministic CBOR subset, RFC 9528 EDHOC SIGMA-I and
`AuthKEM-EDHOC` specifications and security reductions, RFC 10021 Group OSCORE (Group Mode and
Pairwise Mode) specifications and packet-level reductions, modular EDHOC → Group OSCORE exporter
compositions, defensive missing-check counterexamples, uniform security-parameter-indexed PPT
certificates, and fixed-parameter realizability helpers.
-/
