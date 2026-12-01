# E01 · Larsen’s unlimited-capacity elevator conjecture

Jeremy Larsen posed the conjecture in his 2023 University of Melbourne
Vacation Scholars project, supervised by Peter Taylor. In “Conclusions and
conjecture” he asks whether the unlimited-capacity policy gives stable queues
for every finite number of floors and every finite positive time scale.

- [Larsen’s poster](https://ms.unimelb.edu.au/__data/assets/pdf_file/0008/4524470/Jeremy_Larsen_-_Modelling_queue_stability_of_spatial_queues_with_a_moving_server1.pdf)
- [Taylor, “Spatial queues with a moving server” (2022)](https://doi.org/10.1007/s11134-022-09837-9)

Working model. There are (N) pickup floors and a ground floor. Independent
homogeneous Poisson streams have finite rates (lambda_i), allowed to
differ. When free at ground, the car immediately serves the floor containing
the globally oldest waiting passenger, if any. A trip has one pickup floor.
A fixed gate between dispatch and the return leg admits the whole floor queue
then present, and the car delivers that batch to ground. Trips are bounded by
(B) up through ground unloading and readiness for the next dispatch.
Opening and closing times are fixed and passenger counts do not affect
durations. A gate at dispatch is also covered. The poster leaves the exact
gate instant and event-order convention implicit.

Audit both finite-mean regeneration at empty ground and the deterministic
((N+1)B) arrival-to-ground bound. Check for prior proofs in the polling and
batch-service literature. Deliver a one-page proof and a short local email
draft to Taylor and Larsen.
